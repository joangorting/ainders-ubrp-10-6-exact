#!/usr/bin/env python3
"""
v8_ghost_rankl.py — Sound v8 Ghost-Closing + Sound-RMAX Rank + Exact-Time LIFO Cut U-BRP Solver.

Implements Fable's `FABLE_V8_GHOST_RANKL_BLUEPRINT.md` with all mandatory fixes from
Astra #2b's independent soundness audit (`V8_AUDIT.md` & `UbrpV8Soundness.lean`):
  - Frozen `ubrp_bk_v5_rungs.py` (SHA-256 verified, untouched) + audited `gh` extension.
  - Static v8 clauses V1–V7 (`z[x]`, `p3le[x,p]`, `d3[x,s]` with last-move semantics for n >= 4,
    V5 restoring d1 != d2 for bad 3+-movers, V6 guarded by z[x], V7 weight-1 AtMost_k).
  - Extended 12-type stay table including Q, F3, GQ, G3 on ALL stacks (including returns to
    init(x) and d1, and zero-length same-phase stay handling).
  - Lazy V8-N pair nesting over all 12 stay types.
  - Lazy (or eager) V8-H boundary height WITH Astra #2b's mandatory `p <= x` live-label filter
    on retrieval-ended stays.
  - Sound `RMAX = lb1 + k` within-phase rank layer (handles RMAX <= 1 cleanly), same-phase
    chain arcs (m1 < m2 and m2 < m_last), lazy rank arcs (a, b, c) over occurrence-keyed
    departures/arrivals, and exact-time LIFO Cut (X1–X3 with Astra #2b's explicit
    distinct-active-event guards + strict-rank-from-B + typed endpoint comparisons).
  - Ghost-aware ordering oracle (`oracle_v8`): z-blocks contribute closed stays only;
    REAL verdict allowed ONLY when no z-block is active AND independent physical replay passes.
    Uses PySAT Cadical153 if available, with zero-dependency CaDiCaL QuickXplain fallback.
  - Dual independent LRAT verification (`lrat_verify` + upstream `drat-trim/lrat-check`,
    plus optional `cake_lpr` if installed) on every UNSAT bound claim.
"""

from __future__ import annotations

import argparse
import collections
import gzip
import hashlib
import itertools
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

AUTOBRP = Path("/Users/joan/logistics-opt-lab/autostore-brp")
BOLD = AUTOBRP / "bold_sat_bk"
DATA_DIR = AUTOBRP / "data/ubrp_caserta/CRPTestcases_Caserta"
SOL_DIR_H2 = BOLD / "best_sols_10_6/hybrid2"
SOL_DIR_H1 = BOLD / "best_sols_10_6/hybrid1"
CADICAL = AUTOBRP / "tools/cadical/build/cadical"
LRAT_VERIFY = BOLD / "lrat_verify"
LRAT_CHECK = AUTOBRP / "tools/drat-trim/lrat-check"
V5_SCRIPT = BOLD / "ubrp_bk_v5_rungs.py"
EXPECTED_V5_SHA256 = "95c245134583a07fd6aebb955e4f6891082633d3745b8bcf9ee96447d7ef1b24"

RELOC_OUT_TYPES = ("Im", "P", "GP", "Q", "GQ")
RET_OUT_TYPES = ("Ir", "F1", "F2", "F3", "G", "G2", "G3")
ARR_RELOC_TYPES = ("P", "GP", "Q", "GQ")
ARR_FINAL_TYPES = ("F1", "F2", "F3", "G", "G2", "G3")
INIT_TYPES = ("Im", "Ir")

_V5_MOD = None


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def find_cake_lpr() -> Optional[Path]:
    cands = [
        os.environ.get("CAKE_LPR", ""),
        shutil.which("cake_lpr") or "",
        "/tmp/review-ubrp-1206c/build/cake_lpr/cake_lpr",
        str(AUTOBRP / "tools/cake_lpr/cake_lpr"),
    ]
    for c in cands:
        if c:
            p = Path(c)
            if p.exists() and os.access(p, os.X_OK):
                return p
    return None


def load_v5():
    """Load frozen ubrp_bk_v5_rungs.py with SHA-256 verification and Studio path wiring."""
    global _V5_MOD
    if _V5_MOD is not None:
        return _V5_MOD
    actual = sha256_file(V5_SCRIPT)
    assert actual == EXPECTED_V5_SHA256, (
        f"Frozen ubrp_bk_v5_rungs.py SHA-256 mismatch: {actual} != {EXPECTED_V5_SHA256}"
    )
    if str(BOLD) not in sys.path:
        sys.path.insert(0, str(BOLD))
    import ubrp_bold_rungs as ub
    if not hasattr(ub.CNFBuilder, "nvars"):
        ub.CNFBuilder.nvars = property(
            lambda self: self.num_vars,
            lambda self, val: setattr(self, "num_vars", val),
        )
    import ubrp_bk_v5_rungs as v5
    v5.BASE = AUTOBRP
    v5.DATA_DIR = DATA_DIR
    v5.CADICAL = CADICAL
    v5.LRAT_VERIFY = LRAT_VERIFY
    v5.LRAT_CHECK = LRAT_CHECK
    v5.prev_bk.CADICAL = CADICAL
    v5.prev_bk.LRAT_VERIFY = LRAT_VERIFY
    _V5_MOD = v5
    return v5


def load_caserta(path: Path) -> List[List[int]]:
    tok = path.read_text().split()
    S = int(tok[0])
    N = int(tok[1])
    k = 2
    st: List[List[int]] = []
    for _ in range(S):
        h = int(tok[k])
        k += 1
        st.append([int(x) for x in tok[k : k + h]])
        k += h
    assert k == len(tok) and sorted(sum(st, [])) == list(range(1, N + 1)), f"Invalid .dat: {path}"
    return st


def classify(stacks: Sequence[Sequence[int]]) -> Tuple[Dict[int, bool], Dict[int, int], Dict[int, int]]:
    is_bad: Dict[int, bool] = {}
    mb: Dict[int, int] = {}
    init: Dict[int, int] = {}
    for s, st in enumerate(stacks):
        rm = None
        for i, b in enumerate(st):
            init[b] = s
            if i == 0 or b < rm:
                rm = b
                is_bad[b] = False
            else:
                is_bad[b] = True
                mb[b] = rm
    return is_bad, mb, init


def compute_lb1(stacks: Sequence[Sequence[int]]) -> int:
    is_bad, _, _ = classify(stacks)
    return sum(1 for v in is_bad.values() if v)


def normalize_greedy(
    stacks: Sequence[Sequence[int]],
    H: int,
    raw_moves: Sequence[Tuple],
) -> List[Tuple[int, int, int, int]]:
    """
    Shadow-bay greedy-retrieval normalization (Astra #2b V8_AUDIT.md).
    Accepts moves as (b, u, v) or (phase, b, u, v) or (phase, b, u, v, tag).
    Returns normalized list [(phase, block, src, dst)] with cost <= len(raw_moves).
    """
    N = sum(len(s) for s in stacks)
    sh = [list(s) for s in stacks]
    nx = 1
    erased: Set[int] = set()
    out: List[Tuple[int, int, int, int]] = []

    def drain() -> None:
        nonlocal nx
        ch = True
        while ch and nx <= N:
            ch = False
            for s_lst in sh:
                if s_lst and s_lst[-1] == nx:
                    s_lst.pop()
                    erased.add(nx)
                    nx += 1
                    ch = True
                    break

    drain()
    for mv in raw_moves:
        if len(mv) == 3:
            b, u, v = mv
        else:
            b, u, v = mv[1], mv[2], mv[3]
        if b in erased:
            continue
        assert 0 <= u < len(sh) and 0 <= v < len(sh) and u != v, f"Bad stack indices in {mv}"
        assert sh[u] and sh[u][-1] == b, f"Block {b} not on top of stack {u}: {sh[u]}"
        assert len(sh[v]) < H, f"Stack {v} full (H={H}) when pushing {b}"
        sh[u].pop()
        sh[v].append(b)
        out.append((nx, b, u, v))
        drain()
    assert nx == N + 1 and not any(sh), f"Shadow bay not emptied: nx={nx}, sh={sh}"
    return out


def parse_sol(stacks: Sequence[Sequence[int]], H: int, sol_path: Path) -> Tuple[List[Tuple[int, int, int, int]], List[Tuple[int, int, int, int]], int]:
    """Verify a .sol file physically and return (pm_file, pm_greedy, n_relocations)."""
    N = sum(len(s) for s in stacks)
    st = [list(s) for s in stacks]
    nxt = 1
    pm_file: List[Tuple[int, int, int, int]] = []
    claimed: Optional[int] = None
    for ln in sol_path.read_text().splitlines():
        a = ln.split()
        if not a:
            continue
        if a[0] == "MODE":
            assert len(a) == 2 and a[1] == "ubrp", f"Unexpected MODE line: {ln}"
        elif a[0] == "RELOCATIONS":
            claimed = int(a[1])
        elif a[0] == "REL":
            u, v = int(a[1]), int(a[2])
            assert 0 <= u < len(st) and 0 <= v < len(st) and u != v and st[u] and len(st[v]) < H, f"Invalid REL {ln}"
            b = st[u].pop()
            st[v].append(b)
            pm_file.append((nxt, b, u, v))
        elif a[0] == "RET":
            s_idx, p = int(a[1]), int(a[2])
            assert p == nxt and st[s_idx] and st[s_idx][-1] == p, f"Invalid RET {ln}"
            st[s_idx].pop()
            nxt += 1
        else:
            raise AssertionError(f"Unknown sol line: {ln}")
    assert nxt == N + 1 and not any(st), f"Incomplete .sol replay: nxt={nxt}"
    if claimed is not None:
        assert claimed == len(pm_file), f"Claimed {claimed} != {len(pm_file)}"
    pm_greedy = normalize_greedy(stacks, H, pm_file)
    return pm_file, pm_greedy, len(pm_file)


def replay_ordered(stacks: Sequence[Sequence[int]], H: int, seq: Sequence[Tuple]) -> int:
    """
    Independent physical replay of an ordered move sequence [(phase, block, src, dst, ...)].
    Retrieves block p right after the last move of phase p (and also allows greedy check).
    Returns number of relocations or raises AssertionError.
    """
    st = [list(s) for s in stacks]
    N = sum(len(s) for s in st)
    idx = 0
    for p in range(1, N + 1):
        while idx < len(seq) and seq[idx][0] == p:
            x, u, v = seq[idx][1], seq[idx][2], seq[idx][3]
            idx += 1
            assert 0 <= u < len(st) and 0 <= v < len(st) and u != v, ("bad stacks", x, u, v)
            assert st[u] and st[u][-1] == x, ("not on top", x, u, st[u])
            assert len(st[v]) < H, ("height exceeded", x, v, len(st[v]), H)
            st[u].pop()
            st[v].append(x)
        loc = [s for s in range(len(st)) if st[s] and st[s][-1] == p]
        assert loc, ("retrieval blocked", p, st)
        st[loc[0]].pop()
    assert idx == len(seq) and not any(st), ("not emptied", idx, len(seq), st)
    return len(seq)


def write_dimacs(cnf, path: Path) -> None:
    with path.open("w") as f:
        f.write(f"p cnf {cnf.nvars} {len(cnf.clauses)}\n")
        f.write("".join(" ".join(map(str, c)) + " 0\n" for c in cnf.clauses))


def emit_forbid(cnf, conj: Sequence[Tuple[object, bool]]) -> int:
    """
    Forbid the conjunction of (lit_or_const, wanted_bool).
    Constants are 'T' (True) and 'F' (False). Returns 1 if a clause was emitted, 0 if trivially satisfied.
    """
    cl: List[int] = []
    for lit, want in conj:
        if lit == "T":
            if not want:
                return 0
            continue
        if lit == "F":
            if want:
                return 0
            continue
        cl.append(-int(lit) if want else int(lit))
    cnf.add(*cl)
    return 1


def neg_lit(lit: object) -> object:
    if lit == "T":
        return "F"
    if lit == "F":
        return "T"
    return -int(lit)


# ---------------------------------------------------------------------------
# Static v8 Encoder (Frozen v5 + gh + V1–V7)
# ---------------------------------------------------------------------------

def encode_v8(
    stacks: Sequence[Sequence[int]],
    H: int,
    k: int,
    mutants: Optional[Dict[str, bool]] = None,
):
    """
    Build frozen v5 + audited gh + static v8 (V1–V7).

    Supported negative-control mutants (all False in sound mode):
      - v6_no_not_z: drop z[x] positive disjunct from V6
      - strict_p3_gt_p2: enforce p2 < p3 instead of p2 <= p3 in V3
      - z_weight_2: count z[x] with weight 2 in V7 slack cardinality
    """
    mut = mutants or {}
    v5 = load_v5()
    CB = v5.ub.CNFBuilder
    calls: List[Tuple[int, int, List[int], int]] = []
    orig_amk = CB.at_most_k

    def patched_amk(self, lits, kk):
        calls.append((len(self.clauses), self.nvars, list(lits), kk))
        return orig_amk(self, lits, kk)

    CB.at_most_k = patched_amk
    try:
        cnf, meta = v5.encode_bk_v5_cnf([list(s) for s in stacks], H, k, return_varmap=True)
    finally:
        CB.at_most_k = orig_amk

    S = len(stacks)
    meta["is_v8"] = True
    meta["gh"] = {}
    meta["p2g_le_var"] = {}
    meta["d2g"] = {}
    meta["v8_E"] = {}        # x -> var id of E(x) (ex2[x] for bad, gh[x] for good) whenever E(x) > 0
    meta["z"] = {x: 0 for x in range(1, meta["N"] + 1)}
    meta["p3_le_var"] = {}
    meta["d3"] = {}

    if k < 2:
        return cnf, meta

    # Drop v5's final slack AtMost_k counter so we can re-emit V7 with gh and z included
    ncl, nv, lits, kk = calls[-1]
    slack_base = [v for v in meta["ex1"].values() if v != 0] + [v for v in meta["ex2"].values() if v != 0]
    assert lits == slack_base and kk == k, "Last at_most_k call from v5 is not the slack sum"
    del cnf.clauses[ncl:]
    cnf.nvars = nv

    is_bad, mb, init = classify(stacks)
    gh_lits: List[int] = []
    z_lits: List[int] = []

    # Audited gh extension (good blocks g >= 2 when k >= 2)
    for g in meta["good_blocks"]:
        if g <= 1 or meta["ex2"][g] == 0:
            continue
        e2 = meta["ex2"][g]
        if k >= 3:
            gv = cnf.new_var()
            cnf.add(-gv, e2)
            gh_lits.append(gv)
        else:
            gv = 0
        meta["gh"][g] = gv
        for p in range(1, g - 1):
            meta["p2g_le_var"][(g, p)] = cnf.new_var()
        for p in range(1, g - 2):
            cnf.add(-meta["p2g_le_var"][(g, p)], meta["p2g_le_var"][(g, p + 1)])
        for p in range(1, g - 1):
            cnf.add(-e2, -meta["p2g_le_var"][(g, p)], meta["p1_le_var"][(g, p)])
        ds = []
        for s in range(S):
            meta["d2g"][(g, s)] = cnf.new_var()
            ds.append(meta["d2g"][(g, s)])
        cnf.exactly_one(ds)
        for s in range(S):
            if s != init[g]:
                cnf.add(-e2, -meta["d1"][(g, s)], -meta["d2g"][(g, s)])

    # Static v8 V1–V6 for every block x where E(x) is a variable (> 0)
    def p2_lit(x: int, p: int):
        if p <= 0:
            return "F"
        if p >= x - 1:
            return "T"
        return meta["p2_le_var"][(x, p)] if is_bad[x] else meta["p2g_le_var"][(x, p)]

    def p3_lit(x: int, p: int):
        if p <= 0:
            return "F"
        if p >= x - 1:
            return "T"
        return meta["p3_le_var"][(x, p)]

    for x in range(1, meta["N"] + 1):
        if is_bad[x]:
            E_var = meta["ex2"][x]
            can_z = (k >= 3)
            D2_tab = meta["d2"]
        else:
            E_var = meta["gh"].get(x, 0)
            can_z = (k >= 4)
            D2_tab = meta["d2g"]

        if E_var == 0:
            continue

        meta["v8_E"][x] = E_var
        if can_z:
            zv = cnf.new_var()
            meta["z"][x] = zv
            z_lits.append(zv)
            # V2: ¬z[x] ∨ E(x)
            cnf.add(-zv, E_var)
        else:
            zv = 0
            meta["z"][x] = 0

        # Allocate p3le[x, p] for p = 1..x-2
        for p in range(1, x - 1):
            meta["p3_le_var"][(x, p)] = cnf.new_var()

        # V1: ¬p3le[x, p] ∨ p3le[x, p+1] for p = 1..x-3
        for p in range(1, x - 2):
            cnf.add(-meta["p3_le_var"][(x, p)], meta["p3_le_var"][(x, p + 1)])

        # V3: ¬E(x) ∨ ¬p3le[x, p] ∨ P2le(x, p)  (p2 <= p3)
        if mut.get("strict_p3_gt_p2", False):
            # Mutant: strict p2 < p3, i.e., E(x) ∧ p3 <= p => p2 <= p - 1
            for p in range(1, x):
                emit_forbid(cnf, [(E_var, True), (p3_lit(x, p), True), (p2_lit(x, p - 1), False)])
        else:
            for p in range(1, x - 1):
                cnf.add(-E_var, -meta["p3_le_var"][(x, p)], p2_lit(x, p))

        # V4: exactly-one over s of d3[x, s] (ALL stacks s, including init(x) and d1)
        d3s = []
        for s in range(S):
            meta["d3"][(x, s)] = cnf.new_var()
            d3s.append(meta["d3"][(x, s)])
        cnf.exactly_one(d3s)

        # V5: restore ¬ex2[b] ∨ ¬d1[b, s] ∨ ¬d2[b, s] for bad b, s != init(b)
        if is_bad[x]:
            for s in range(S):
                if s != init[x]:
                    cnf.add(-E_var, -meta["d1"][(x, s)], -meta["d2"][(x, s)])

        # V6: ¬E(x) ∨ z[x] ∨ ¬D2(x, s) ∨ ¬d3[x, s] for all s
        drop_z = mut.get("v6_no_not_z", False)
        for s in range(S):
            if zv > 0 and not drop_z:
                cnf.add(-E_var, zv, -D2_tab[(x, s)], -meta["d3"][(x, s)])
            else:
                cnf.add(-E_var, -D2_tab[(x, s)], -meta["d3"][(x, s)])

    # V7: AtMost_k over all ex1, ex2, gh, z (weight 1 each; mutant z_weight_2 duplicates z_lits)
    all_slack = slack_base + gh_lits + z_lits + (z_lits if mut.get("z_weight_2", False) else [])
    cnf.at_most_k(all_slack, k)
    return cnf, meta


# ---------------------------------------------------------------------------
# V8 Context: Stay Table, V8-N, V8-H, Static TR, Rank Layer, X1–X3 + Cut
# ---------------------------------------------------------------------------

class V8Ctx:
    def __init__(self, cnf, meta: dict, stacks: Sequence[Sequence[int]], rmax: Optional[int] = None):
        self.cnf = cnf
        self.m = meta
        self.stacks = [list(s) for s in stacks]
        self.is_bad, self.mb, self.init = classify(stacks)
        self.pos = {x: i for st in stacks for i, x in enumerate(st)}
        self.S = len(stacks)
        self.N = meta["N"]
        self.k = meta["k"]
        self.lb1 = meta["lb1"]
        self.rmax = (self.lb1 + self.k) if rmax is None else int(rmax)

        self.gh = meta.get("gh", {})
        self.p2g = meta.get("p2g_le_var", {})
        self.d2g = meta.get("d2g", {})
        self.v8_E = meta.get("v8_E", {})
        self.z = meta.get("z", {})
        self.p3 = meta.get("p3_le_var", {})
        self.d3 = meta.get("d3", {})

        # Tracking added lazy constraints for clean regeneration & logging
        self.pair_keys: Set[Tuple[int, str, int, str, int]] = set()
        self.pair_keys_order: List[Tuple[int, str, int, str, int]] = []
        self.height_keys: Set[Tuple[int, int]] = set()
        self.height_keys_order: List[Tuple[int, int]] = []
        self.rank_arc_keys: Set[Tuple] = set()
        self.rank_arc_keys_order: List[Tuple] = []
        self.lifo_cut_keys: Set[Tuple[int, str, int, str, int]] = set()
        self.lifo_cut_keys_order: List[Tuple[int, str, int, str, int]] = []

        # Rank variables & exact-time ordering auxiliaries
        self.RK: Dict[Tuple[int, int], List[int]] = {}
        self.chain_added: Set[Tuple[int, int, int]] = set()
        self.EQ: Dict[Tuple[Tuple[int, int], Tuple[int, int]], int] = {}
        self.B: Dict[Tuple[Tuple[int, int], Tuple[int, int]], int] = {}

    # --- Phase order literals ---
    def exlit(self, d: Dict[int, int], x: int, want: bool):
        v = d.get(x, 0)
        if v == 0:
            return "F" if want else "T"
        return v if want else -v

    def p1le(self, x: int, p: int):
        ub = self.mb[x] if self.is_bad[x] else (x - 1)
        if p <= 0:
            return "F"
        if p >= ub:
            return "T"
        return self.m["p1_le_var"][(x, p)]

    def p2le(self, x: int, p: int):
        if p <= 0:
            return "F"
        if p >= x - 1:
            return "T"
        return self.m["p2_le_var"][(x, p)]

    def p2gle(self, x: int, p: int):
        if p <= 0:
            return "F"
        if p >= x - 1:
            return "T"
        return self.p2g[(x, p)]

    def p3le(self, x: int, p: int):
        if p <= 0:
            return "F"
        if p >= x - 1:
            return "T"
        return self.p3[(x, p)]

    # --- Move-key helpers: mv_key = (x, idx) with idx in {1, 2, 3} ---
    def mv_ub(self, mv: Tuple[int, int]) -> int:
        x, idx = mv
        if idx == 1:
            return self.mb[x] if self.is_bad[x] else (x - 1)
        return x - 1

    def mv_ple(self, mv: Tuple[int, int], p: int):
        x, idx = mv
        if idx == 1:
            return self.p1le(x, p)
        if idx == 2:
            return self.p2le(x, p) if self.is_bad[x] else self.p2gle(x, p)
        if idx == 3:
            return self.p3le(x, p)
        raise ValueError(mv)

    def mv_active(self, mv: Tuple[int, int]):
        x, idx = mv
        if idx == 1:
            return "T" if self.is_bad[x] else self.exlit(self.m["ex1"], x, True)
        if idx == 2:
            return self.exlit(self.m["ex1"], x, True) if self.is_bad[x] else self.exlit(self.m["ex2"], x, True)
        if idx == 3:
            return self.exlit(self.m["ex2"], x, True) if self.is_bad[x] else self.exlit(self.gh, x, True)
        raise ValueError(mv)

    # --- Extended 12-type Stay Table ---
    def types(self, x: int, s: int) -> List[str]:
        """All possible stay types of block x in stack s (supports returns to init(x) and d1)."""
        out: List[str] = []
        if self.is_bad[x]:
            if self.init[x] == s:
                out.append("Im")
            else:
                out.extend(["P", "F1"])
            if self.m["ex1"].get(x, 0) != 0:
                out.append("F2")
            if x in self.v8_E:
                out.extend(["Q", "F3"])
        else:
            if self.init[x] == s:
                out.append("Ir")
                if x >= 2 and self.m["ex1"].get(x, 0) != 0:
                    out.append("Im")
            else:
                if x >= 2 and self.m["ex1"].get(x, 0) != 0:
                    out.append("G")
                if x in self.gh:
                    out.append("GP")
            if x in self.gh:
                out.append("G2")
            if x in self.v8_E:
                out.extend(["GQ", "G3"])
        return out

    def guards(self, x: int, t: str, s: int) -> List[object]:
        m = self.m
        if t == "Ir":
            if self.is_bad[x] or self.init[x] != s:
                return ["F"]
            return [self.exlit(m["ex1"], x, False)]
        if t == "Im":
            if self.init[x] != s:
                return ["F"]
            return [] if self.is_bad[x] else [self.exlit(m["ex1"], x, True)]
        if t == "P":
            if not self.is_bad[x] or self.init[x] == s:
                return ["F"]
            return [self.exlit(m["ex1"], x, True), m["d1"][(x, s)]]
        if t == "F1":
            if not self.is_bad[x] or self.init[x] == s:
                return ["F"]
            return [self.exlit(m["ex1"], x, False), m["d1"][(x, s)]]
        if t == "F2":
            if not self.is_bad[x]:
                return ["F"]
            return [self.exlit(m["ex1"], x, True), self.exlit(m["ex2"], x, False), m["d2"].get((x, s), "F")]
        if t == "Q":
            if not self.is_bad[x] or x not in self.v8_E:
                return ["F"]
            return [self.exlit(m["ex2"], x, True), self.exlit(self.z, x, False), m["d2"].get((x, s), "F")]
        if t == "F3":
            if not self.is_bad[x] or x not in self.v8_E:
                return ["F"]
            return [self.exlit(m["ex2"], x, True), self.d3.get((x, s), "F")]
        if t == "G":
            if self.is_bad[x] or x < 2 or self.init[x] == s:
                return ["F"]
            return [self.exlit(m["ex1"], x, True), self.exlit(m["ex2"], x, False), m["d1"].get((x, s), "F")]
        if t == "GP":
            if self.is_bad[x] or x not in self.gh or self.init[x] == s:
                return ["F"]
            return [self.exlit(m["ex2"], x, True), m["d1"].get((x, s), "F")]
        if t == "G2":
            if self.is_bad[x] or x not in self.gh:
                return ["F"]
            return [self.exlit(m["ex2"], x, True), self.exlit(self.gh, x, False), self.d2g.get((x, s), "F")]
        if t == "GQ":
            if self.is_bad[x] or x not in self.v8_E:
                return ["F"]
            return [self.exlit(self.gh, x, True), self.exlit(self.z, x, False), self.d2g.get((x, s), "F")]
        if t == "G3":
            if self.is_bad[x] or x not in self.v8_E:
                return ["F"]
            return [self.exlit(self.gh, x, True), self.d3.get((x, s), "F")]
        raise ValueError(f"Unknown stay type: {t}")

    def in_le(self, x: int, t: str, p: int):
        if t in ("Im", "Ir"):
            return "T"
        if t in ("P", "F1", "G", "GP"):
            return self.p1le(x, p)
        if t in ("F2", "Q"):
            return self.p2le(x, p)
        if t in ("G2", "GQ"):
            return self.p2gle(x, p)
        if t in ("F3", "G3"):
            return self.p3le(x, p)
        raise ValueError(f"Unknown stay type in in_le: {t}")

    def out_le(self, x: int, t: str, q: int):
        if t == "Im":
            return self.p1le(x, q)
        if t == "P":
            return self.p2le(x, q)
        if t == "GP":
            return self.p2gle(x, q)
        if t in ("Q", "GQ"):
            return self.p3le(x, q)
        raise ValueError(f"out_le called on non-relocation-out stay type: {t}")

    def stay_endpoints(self, x: int, t: str) -> Tuple[Tuple, Tuple]:
        """Return typed exact-time endpoints (in_ev, out_ev) for stay (x, t)."""
        if t == "Ir":
            return (("I", self.pos[x]), ("R", x))
        if t == "Im":
            return (("I", self.pos[x]), ("M", (x, 1)))
        if t in ("P", "GP"):
            return (("M", (x, 1)), ("M", (x, 2)))
        if t in ("F1", "G"):
            return (("M", (x, 1)), ("R", x))
        if t in ("F2", "G2"):
            return (("M", (x, 2)), ("R", x))
        if t in ("Q", "GQ"):
            return (("M", (x, 2)), ("M", (x, 3)))
        if t in ("F3", "G3"):
            return (("M", (x, 3)), ("R", x))
        raise ValueError(f"Unknown stay type: {t}")

    # --- V8-N: Pair Nesting ---
    def add_pair(self, a: int, tA: str, c: int, tC: str, s: int, track: bool = True) -> int:
        if self.k < 1 or a == c or tC in INIT_TYPES:
            return 0
        key = (a, tA, c, tC, s)
        if track and key in self.pair_keys:
            return 0
        ga = self.guards(a, tA, s)
        gc = self.guards(c, tC, s)
        if "F" in ga or "F" in gc:
            return 0
        if track:
            self.pair_keys.add(key)
            self.pair_keys_order.append(key)
        base = [(g, True) for g in ga + gc if g != "T"]
        n = 0
        N = self.N
        cnf = self.cnf
        c_reloc = tC in ARR_RELOC_TYPES
        if tA in RELOC_OUT_TYPES:
            for q in range(1, N):
                if self.out_le(a, tA, q) == "F":
                    continue
                if self.out_le(a, tA, q - 1) == "T":
                    break
                if not c_reloc and c < q:
                    continue
                conj = base + [
                    (self.out_le(a, tA, q), True),
                    (self.out_le(a, tA, q - 1), False),
                    (self.in_le(c, tC, q - 1), True),
                ]
                if c_reloc:
                    conj.append((self.out_le(c, tC, q), False))
                if tA == "Im":
                    n += emit_forbid(cnf, conj)
                else:
                    for p in range(1, q - 1):
                        n += emit_forbid(cnf, conj + [(self.in_le(a, tA, p), True), (self.in_le(c, tC, p), False)])
        else:
            # a leaves by retrieval at a + 0.5
            if not c_reloc and c < a:
                return 0
            conj = base + [(self.in_le(c, tC, a), True)]
            if c_reloc:
                conj.append((self.out_le(c, tC, a), False))
            if tA == "Ir":
                n += emit_forbid(cnf, conj)
            else:
                for p in range(1, a):
                    n += emit_forbid(cnf, conj + [(self.in_le(a, tA, p), True), (self.in_le(c, tC, p), False)])
        return n

    def add_all_pairs_eager(self) -> int:
        n = 0
        for s in range(self.S):
            for a in range(1, self.N + 1):
                for tA in self.types(a, s):
                    for c in range(1, self.N + 1):
                        if c == a:
                            continue
                        for tC in self.types(c, s):
                            if tC in INIT_TYPES:
                                continue
                            n += self.add_pair(a, tA, c, tC, s)
        return n

    # --- V8-H: Boundary Height (with Astra #2b mandatory p <= x filter!) ---
    def add_height_boundary(
        self,
        H: int,
        s: int,
        p: int,
        v8h_no_p_le_x: bool = False,
        track: bool = True,
    ) -> int:
        key = (s, p)
        if track and key in self.height_keys:
            return 0
        if track:
            self.height_keys.add(key)
            self.height_keys_order.append(key)
        cnf = self.cnf
        before_cl = len(cnf.clauses)
        lits: List[int] = []
        # Astra #2b mandatory fix: iterate x >= p so retrieval-ended stays require p <= x!
        # Negative-control mutant `v8h_no_p_le_x=True` drops this filter on retrieval-ended stays.
        x_start = 1 if v8h_no_p_le_x else p
        for x in range(x_start, self.N + 1):
            for t in self.types(x, s):
                if v8h_no_p_le_x and (t in RELOC_OUT_TYPES) and x < p:
                    continue
                g = self.guards(x, t, s)
                if "F" in g:
                    continue
                il = self.in_le(x, t, p)
                if il == "F":
                    continue
                conj = [(q, True) for q in g if q != "T"]
                if il != "T":
                    conj.append((il, True))
                if t in RELOC_OUT_TYPES:
                    ol = self.out_le(x, t, p)
                    if ol == "T":
                        continue
                    if ol != "F":
                        conj.append((ol, False))
                aux = cnf.new_var()
                cnf.add(*([(-int(l) if w else int(l)) for l, w in conj] + [aux]))
                lits.append(aux)
        if len(lits) > H:
            cnf.at_most_k(lits, H)
        return len(cnf.clauses) - before_cl

    def add_height_all(self, H: int, v8h_no_p_le_x: bool = False) -> int:
        n = 0
        for s in range(self.S):
            for p in range(1, self.N):
                n += self.add_height_boundary(H, s, p, v8h_no_p_le_x=v8h_no_p_le_x)
        return n

    # --- Static Transfer-Reversal Family (extended to v8, no rank vars needed) ---
    def add_static_tr(self) -> Tuple[int, int]:
        """Static same-phase transfer reversal: x above y in A, both move A->B in q, x leaves B first."""
        ncl = 0
        nfam = 0
        S, N = self.S, self.N
        for y in range(1, N + 1):
            A = self.init[y]
            arr_y = ["P", "F1"] if self.is_bad[y] else (
                (["G"] if y >= 2 and self.m["ex1"].get(y, 0) != 0 else []) + (["GP"] if y in self.gh else [])
            )
            for x in range(1, N + 1):
                if x == y:
                    continue
                cand_x: List[Tuple[str, List[str]]] = []
                if self.init[x] == A:
                    if self.pos[x] > self.pos[y]:
                        ax = ["P", "F1"] if self.is_bad[x] else (
                            (["G"] if x >= 2 and self.m["ex1"].get(x, 0) != 0 else []) + (["GP"] if x in self.gh else [])
                        )
                        cand_x.append(("Im", ax))
                else:
                    if self.is_bad[x] and self.m["ex1"].get(x, 0) != 0:
                        cand_x.append(("P", ["F2"] + (["Q"] if x in self.v8_E else [])))
                    elif (not self.is_bad[x]) and x in self.gh:
                        cand_x.append(("GP", ["G2"] + (["GQ"] if x in self.v8_E else [])))
                # Also Q/GQ departing A -> F3/G3 arriving B (for any A, including A == init[x])
                if x in self.v8_E:
                    cand_x.append(("Q" if self.is_bad[x] else "GQ", ["F3" if self.is_bad[x] else "G3"]))

                for tDx, arr_x in cand_x:
                    for B in range(S):
                        if B == A:
                            continue
                        for tAx in arr_x:
                            for tAy in arr_y:
                                cond = (
                                    (tAx in ARR_FINAL_TYPES and tAy in ARR_FINAL_TYPES and x < y)
                                    or (tAx in ARR_FINAL_TYPES and tAy in ARR_RELOC_TYPES)
                                    or (tAx in ARR_RELOC_TYPES and tAy in ARR_FINAL_TYPES)
                                )
                                if not cond:
                                    continue
                                ga_x = self.guards(x, tDx, A)
                                gb_x = self.guards(x, tAx, B)
                                ga_y = self.guards(y, "Im", A)
                                gb_y = self.guards(y, tAy, B)
                                if any("F" in g for g in (ga_x, gb_x, ga_y, gb_y)):
                                    continue
                                base = [(g, True) for g in ga_x + gb_x + ga_y + gb_y if g != "T"]
                                c_fam = 0
                                for q2 in range(1, N):
                                    conj = list(base)
                                    conj += [
                                        (self.out_le(x, tDx, q2), True),
                                        (self.out_le(x, tDx, q2 - 1), False),
                                        (self.out_le(y, "Im", q2), True),
                                        (self.out_le(y, "Im", q2 - 1), False),
                                    ]
                                    if tDx != "Im":
                                        conj.append((self.in_le(x, tDx, q2 - 1), True))
                                    if tAx in ARR_FINAL_TYPES and tAy in ARR_RELOC_TYPES:
                                        conj.append((self.out_le(y, tAy, x), False))
                                    elif tAx in ARR_RELOC_TYPES and tAy in ARR_FINAL_TYPES:
                                        conj.append((self.out_le(x, tAx, y), True))
                                        conj.append((self.out_le(x, tAx, q2), False))
                                    c_fam += emit_forbid(self.cnf, conj)
                                if c_fam:
                                    nfam += 1
                                    ncl += c_fam
        return nfam, ncl

    # --- Sound RMAX Rank Layer & Same-Phase Chain Arcs ---
    def _emit_rank_lt(self, guard_lits: Sequence[Tuple[object, bool]], mv_first: Tuple[int, int], mv_second: Tuple[int, int]) -> int:
        """Emit (conj(guard_lits)) => rank(mv_first) < rank(mv_second) safely for any RMAX >= 0."""
        assert mv_first != mv_second, f"Cannot order move before itself: {mv_first}"
        R = self.rmax
        if R <= 1:
            return emit_forbid(self.cnf, list(guard_lits))
        f = self.ensure_rank(mv_first)
        s = self.ensure_rank(mv_second)
        n = 0
        # rank(second) > 0  <=> ¬s[0]
        n += emit_forbid(self.cnf, list(guard_lits) + [(s[0], True)])
        # for t = 1..R-2: s[t] => f[t-1]
        for t in range(1, R - 1):
            n += emit_forbid(self.cnf, list(guard_lits) + [(s[t], True), (f[t - 1], False)])
        # rank(first) <= R-2 <=> f[R-2]
        n += emit_forbid(self.cnf, list(guard_lits) + [(f[R - 2], False)])
        return n

    def ensure_chain_arc(self, x: int, i1: int, i2: int) -> int:
        """Emit [Active(x,i2) ∧ phase(x,i1) == phase(x,i2)] => rank(x,i1) < rank(x,i2)."""
        ckey = (x, i1, i2)
        if ckey in self.chain_added:
            return 0
        self.chain_added.add(ckey)
        mv1, mv2 = (x, i1), (x, i2)
        act2 = self.mv_active(mv2)
        if act2 == "F":
            return 0
        # Ensure rank ladders exist without infinite recursion
        if mv1 not in self.RK:
            self._alloc_rank_only(mv1)
        if mv2 not in self.RK:
            self._alloc_rank_only(mv2)
        A = self.cnf.new_var()
        ub = min(self.mv_ub(mv1), self.mv_ub(mv2))
        n = 0
        for q in range(1, ub + 1):
            conj = [
                (act2, True),
                (self.mv_ple(mv1, q), True),
                (self.mv_ple(mv1, q - 1), False),
                (self.mv_ple(mv2, q), True),
                (self.mv_ple(mv2, q - 1), False),
                (A, False),
            ]
            n += emit_forbid(self.cnf, conj)
        n += self._emit_rank_lt([(A, True)], mv1, mv2)
        return n

    def _alloc_rank_only(self, mv: Tuple[int, int]) -> List[int]:
        if mv in self.RK:
            return self.RK[mv]
        R = self.rmax
        if R <= 1:
            self.RK[mv] = []
            return []
        vs = [self.cnf.new_var() for _ in range(R - 1)]
        for t in range(R - 2):
            self.cnf.add(-vs[t], vs[t + 1])
        self.RK[mv] = vs
        return vs

    def ensure_rank(self, mv: Tuple[int, int]) -> List[int]:
        """Allocate rank ladder for mv = (x, idx) and emit its same-phase chain arcs."""
        vs = self._alloc_rank_only(mv)
        x, idx = mv
        if idx >= 2 and self.mv_active((x, 2)) != "F":
            self.ensure_chain_arc(x, 1, 2)
        if idx >= 3 and self.mv_active((x, 3)) != "F":
            self.ensure_chain_arc(x, 2, 3)
        return vs

    # --- Lazy Rank Arcs (a, b, c) over Occurrence-Keyed Stays ---
    def _part_conj(self, part: Tuple[str, int, str, int], q2: int):
        side, x, t, st = part
        g = self.guards(x, t, st)
        if "F" in g:
            return None
        base = [(v, True) for v in g if v != "T"]
        if side == "D":
            return base + [(self.out_le(x, t, q2), True), (self.out_le(x, t, q2 - 1), False)]
        return base + [(self.in_le(x, t, q2), True), (self.in_le(x, t, q2 - 1), False)]

    def _part_mvid(self, part: Tuple[str, int, str, int]) -> Tuple[int, int]:
        side, x, t, _ = part
        in_ev, out_ev = self.stay_endpoints(x, t)
        ev = out_ev if side == "D" else in_ev
        assert ev[0] == "M", f"Part {part} does not correspond to a move event: {ev}"
        return ev[1]

    def add_rank_arc(
        self,
        arc_kind: str,
        px: Tuple[str, int, str, int],
        py: Tuple[str, int, str, int],
        track: bool = True,
    ) -> int:
        """
        Emit lazy rank arc:
          - 'a': px=('D',x,tDx,s), py=('D',y,tDy,s) with tDy=='Im' and (x above y) => rank(px) < rank(py)
          - 'c': px=('A',x,tAx,s), py=('D',y,tDy,s) => rank(py) < rank(px)
          - 'b': px=('A',x,tAx,s), py=('A',y,tAy,s) with x leaving strictly before y => rank(py) < rank(px)
        """
        key = (arc_kind, px, py)
        if track and key in self.rank_arc_keys:
            return 0
        _, x, tx, sx = px
        _, y, ty, sy = py
        assert x != y, f"Rank arc on same block: {key}"
        if arc_kind == "a":
            assert ty == "Im" and (tx != "Im" or self.pos[x] > self.pos[y]), f"Invalid arc(a): {key}"
        elif arc_kind == "b" and tx in ARR_FINAL_TYPES and ty in ARR_FINAL_TYPES:
            assert x < y, f"Invalid arc(b) final/final: {key}"
        if "F" in self.guards(x, tx, sx) or "F" in self.guards(y, ty, sy):
            return 0
        if track:
            self.rank_arc_keys.add(key)
            self.rank_arc_keys_order.append(key)

        A = self.cnf.new_var()
        n = 0
        for q2 in range(1, self.N):
            cx = self._part_conj(px, q2)
            cy = self._part_conj(py, q2)
            if cx is None or cy is None:
                return 0
            extra: List[Tuple[object, bool]] = []
            if arc_kind == "a":
                if tx != "Im":
                    extra.append((self.in_le(x, tx, q2 - 1), True))
            elif arc_kind == "c":
                if ty != "Im":
                    extra.append((self.in_le(y, ty, q2 - 1), True))
                if tx in ARR_RELOC_TYPES:
                    extra.append((self.out_le(x, tx, q2), False))
            elif arc_kind == "b":
                if tx in ARR_FINAL_TYPES and ty in ARR_FINAL_TYPES:
                    pass
                elif tx in ARR_FINAL_TYPES and ty in ARR_RELOC_TYPES:
                    extra.append((self.out_le(y, ty, x), False))
                elif tx in ARR_RELOC_TYPES and ty in ARR_FINAL_TYPES:
                    extra.append((self.out_le(x, tx, y), True))
                    extra.append((self.out_le(x, tx, q2), False))
                else:
                    return 0
            else:
                raise ValueError(arc_kind)
            n += emit_forbid(self.cnf, cx + cy + extra + [(A, False)])

        pf, ps = (px, py) if arc_kind == "a" else (py, px)
        n += self._emit_rank_lt([(A, True)], self._part_mvid(pf), self._part_mvid(ps))
        return n

    def add_rank_arcs_from_stays(self, stays: Sequence[Tuple]) -> Tuple[int, int]:
        """Extract all violated/applicable same-phase rank arcs (a, b, c) directly from decoded stays."""
        deps_by_ps: Dict[Tuple[int, int], List[Tuple]] = collections.defaultdict(list)
        arrs_by_ps: Dict[Tuple[int, int], List[Tuple]] = collections.defaultdict(list)
        for st in stays:
            x, t, s, tin, tout, in_ev, out_ev = st
            if t in RELOC_OUT_TYPES:
                deps_by_ps[(int(tout), s)].append(st)
            if t not in INIT_TYPES:
                arrs_by_ps[(int(tin), s)].append(st)

        new_arcs = 0
        new_cl = 0
        all_ps = set(deps_by_ps.keys()) | set(arrs_by_ps.keys())
        for q, s in sorted(all_ps):
            deps = deps_by_ps.get((q, s), [])
            arrs = arrs_by_ps.get((q, s), [])

            # Arc (a): same source stack s, both present before phase q, x above y -> move(x) < move(y)
            for dx in deps:
                for dy in deps:
                    if dx[0] == dy[0]:
                        continue
                    if dx[3] < q and dy[3] < q and dy[1] == "Im":
                        if (dx[1] == "Im" and self.pos[dx[0]] > self.pos[dy[0]]) or (dx[1] in ARR_RELOC_TYPES):
                            px = ("D", dx[0], dx[1], s)
                            py = ("D", dy[0], dy[1], s)
                            if ("a", px, py) not in self.rank_arc_keys:
                                c = self.add_rank_arc("a", px, py)
                                if c:
                                    new_arcs += 1
                                    new_cl += c

            # Arc (c): y present in s before phase q & leaving; x arriving in s & staying past q -> dep(y) < arr(x)
            for ax in arrs:
                if ax[4] <= q:
                    continue
                for dy in deps:
                    if ax[0] == dy[0]:
                        continue
                    if dy[3] < q:
                        px = ("A", ax[0], ax[1], s)
                        py = ("D", dy[0], dy[1], s)
                        if ("c", px, py) not in self.rank_arc_keys:
                            c = self.add_rank_arc("c", px, py)
                            if c:
                                new_arcs += 1
                                new_cl += c

            # Arc (b): both arrive in s in phase q, x stays past q and leaves strictly before y -> arr(y) < arr(x)
            for ax in arrs:
                if ax[4] <= q:
                    continue
                for ay in arrs:
                    if ax[0] == ay[0]:
                        continue
                    if ax[4] < ay[4]:
                        tx, ty = ax[1], ay[1]
                        if (
                            (tx in ARR_FINAL_TYPES and ty in ARR_FINAL_TYPES and ax[0] < ay[0])
                            or (tx in ARR_FINAL_TYPES and ty in ARR_RELOC_TYPES)
                            or (tx in ARR_RELOC_TYPES and ty in ARR_FINAL_TYPES)
                        ):
                            px = ("A", ax[0], tx, s)
                            py = ("A", ay[0], ty, s)
                            if ("b", px, py) not in self.rank_arc_keys:
                                c = self.add_rank_arc("b", px, py)
                                if c:
                                    new_arcs += 1
                                    new_cl += c
        return new_arcs, new_cl

    # --- Exact-Time Ordering (X1, X2, X3, Strict-Rank-from-B) & Guarded LIFO Cut ---
    def _ensure_eq_and_B(self, m1: Tuple[int, int], m2: Tuple[int, int]) -> int:
        """
        Ensure directional B(m1, m2) (and B(m2, m1) + symmetric Eq(m1, m2)) exist for DISTINCT moves m1 != m2.
        Emits X1, Eq, X2, Astra #2b guarded X3, antisymmetry, and strict-rank-from-B.
        """
        assert m1 != m2, f"Diagonal B({m1},{m2}) must be folded to constant F"
        if (m1, m2) in self.B:
            return self.B[(m1, m2)]

        u, v = (m1, m2) if m1 < m2 else (m2, m1)
        if (u, v) not in self.EQ:
            eq_v = self.cnf.new_var()
            self.EQ[(u, v)] = eq_v
            bu = self.cnf.new_var()
            bv = self.cnf.new_var()
            self.B[(u, v)] = bu
            self.B[(v, u)] = bv

            # Eq: same phase p => Eq(u, v)
            ub_min = min(self.mv_ub(u), self.mv_ub(v))
            for p in range(1, ub_min + 1):
                emit_forbid(
                    self.cnf,
                    [
                        (self.mv_ple(u, p), True),
                        (self.mv_ple(u, p - 1), False),
                        (self.mv_ple(v, p), True),
                        (self.mv_ple(v, p - 1), False),
                        (eq_v, False),
                    ],
                )

            # X1: phase(e) <= p < phase(f) => B(e, f) (both directions)
            for e, f, b_ef in ((u, v, bu), (v, u, bv)):
                for p in range(1, self.mv_ub(f)):
                    emit_forbid(self.cnf, [(self.mv_ple(e, p), True), (self.mv_ple(f, p), False), (b_ef, False)])

            # X2: Eq ∧ rank(e) <= t < rank(f) => B(e, f) (both directions)
            if self.rmax >= 2:
                ru = self.ensure_rank(u)
                rv = self.ensure_rank(v)
                for t in range(self.rmax - 1):
                    self.cnf.add(-eq_v, -ru[t], rv[t], bu)
                    self.cnf.add(-eq_v, -rv[t], ru[t], bv)

            # X3 (Astra #2b fixed): ¬Active(u) ∨ ¬Active(v) ∨ ¬Eq(u,v) ∨ B(u,v) ∨ B(v,u)
            act_u = self.mv_active(u)
            act_v = self.mv_active(v)
            emit_forbid(self.cnf, [(act_u, True), (act_v, True), (eq_v, True), (bu, False), (bv, False)])

            # Antisymmetry of strict time <: ¬B(u,v) ∨ ¬B(v,u)
            self.cnf.add(-bu, -bv)

            # Strict-rank-from-B: (Act(u) ∧ Act(v) ∧ Eq ∧ B(e,f)) => rank(e) < rank(f)
            # Prevents equal-rank cycles in B across LIFOx3+ cores while remaining 100% sound under canonical ranks.
            self._emit_rank_lt([(act_u, True), (act_v, True), (eq_v, True), (bu, True)], u, v)
            self._emit_rank_lt([(act_u, True), (act_v, True), (eq_v, True), (bv, True)], v, u)

        return self.B[(m1, m2)]

    def before_lit(self, e1: Tuple, e2: Tuple):
        """
        Typed exact-time strict precedence literal for endpoints ('I', depth), ('M', (x,idx)), ('R', x).
        Returns 'T', 'F', or an int literal.
        """
        if e1 == e2:
            return "F"
        k1, v1 = e1
        k2, v2 = e2
        if k1 == "I":
            if k2 == "I":
                return "T" if v1 < v2 else "F"
            return "T"
        if k2 == "I":
            return "F"
        if k1 == "R" and k2 == "R":
            return "T" if v1 < v2 else "F"
        if k1 == "M" and k2 == "R":
            # move m1 strictly before RET(v2) <=> phase(m1) <= v2
            return self.mv_ple(v1, v2)
        if k1 == "R" and k2 == "M":
            # RET(v1) strictly before move m2 <=> phase(m2) > v1 <=> ¬ple(m2, v1)
            return neg_lit(self.mv_ple(v2, v1))
        # Both 'M' and distinct
        return self._ensure_eq_and_B(v1, v2)

    def add_exact_lifo_cut(
        self,
        a: int,
        tA: str,
        c: int,
        tC: str,
        s: int,
        track: bool = True,
    ) -> int:
        """
        Emit exact-time LIFO Cut:
          ¬G_a ∨ ¬G_c ∨ ¬B(in_a, in_c) ∨ ¬B(in_c, out_a) ∨ ¬B(out_a, out_c)
        """
        if a == c:
            return 0
        key = (a, tA, c, tC, s)
        if track and key in self.lifo_cut_keys:
            return 0
        ga = self.guards(a, tA, s)
        gc = self.guards(c, tC, s)
        if "F" in ga or "F" in gc:
            return 0
        if track:
            self.lifo_cut_keys.add(key)
            self.lifo_cut_keys_order.append(key)

        before_cl = len(self.cnf.clauses)
        in_a, out_a = self.stay_endpoints(a, tA)
        in_c, out_c = self.stay_endpoints(c, tC)
        b1 = self.before_lit(in_a, in_c)
        b2 = self.before_lit(in_c, out_a)
        b3 = self.before_lit(out_a, out_c)
        if "F" in (b1, b2, b3):
            return len(self.cnf.clauses) - before_cl
        conj = [(g, True) for g in ga + gc if g != "T"] + [(b1, True), (b2, True), (b3, True)]
        emit_forbid(self.cnf, conj)
        return len(self.cnf.clauses) - before_cl


# ---------------------------------------------------------------------------
# Decoding, Violations, and Canonical Plan Fixer
# ---------------------------------------------------------------------------

def decode_v8(m: Dict[int, bool], ctx: V8Ctx):
    """
    Decode a SAT model into:
      - stays: [(x, t, s, tin, tout, in_ev, out_ev)]
      - z_blocks: sorted list of blocks with z[x] == True
      - extras: total slack weight (ex1 + ex2 + gh + z)
    Uses occurrence-based event identity — NEVER zips stays by phase equality!
    """
    T = lambda v: (v > 0 and m.get(v, False))
    meta = ctx.m
    S, N = ctx.S, ctx.N
    is_bad, mb, init = ctx.is_bad, ctx.mb, ctx.init

    def read_phase(tab: Dict[Tuple[int, int], int], x: int, ubp: int) -> int:
        for p in range(1, ubp):
            if m.get(tab[(x, p)], False):
                return p
        return ubp

    def read_stack(tab: Dict[Tuple[int, int], int], x: int, skip: Optional[int] = None) -> int:
        cands = [s for s in range(S) if s != skip and m.get(tab[(x, s)], False)]
        assert len(cands) == 1, f"Expected exactly 1 stack for x={x}, got {cands}"
        return cands[0]

    stays = []
    z_blocks: List[int] = []
    extras = 0

    for x in range(1, N + 1):
        e1 = T(meta["ex1"][x])
        e2 = T(meta["ex2"][x])
        zv = T(ctx.z.get(x, 0))
        extras += int(e1) + int(e2) + int(zv)
        if zv:
            z_blocks.append(x)

        if is_bad[x]:
            p1 = read_phase(meta["p1_le_var"], x, mb[x])
            d1 = read_stack(meta["d1"], x, skip=init[x])
            stays.append((x, "Im", init[x], -1, p1, ("I", ctx.pos[x]), ("M", (x, 1))))
            if not e1:
                stays.append((x, "F1", d1, p1, x + 0.5, ("M", (x, 1)), ("R", x)))
            else:
                p2 = read_phase(meta["p2_le_var"], x, x - 1)
                d2 = read_stack(meta["d2"], x)
                stays.append((x, "P", d1, p1, p2, ("M", (x, 1)), ("M", (x, 2))))
                if not e2:
                    stays.append((x, "F2", d2, p2, x + 0.5, ("M", (x, 2)), ("R", x)))
                else:
                    p3 = read_phase(ctx.p3, x, x - 1)
                    d3 = read_stack(ctx.d3, x)
                    if not zv:
                        stays.append((x, "Q", d2, p2, p3, ("M", (x, 2)), ("M", (x, 3))))
                    stays.append((x, "F3", d3, p3, x + 0.5, ("M", (x, 3)), ("R", x)))
        else:
            if not e1:
                stays.append((x, "Ir", init[x], -1, x + 0.5, ("I", ctx.pos[x]), ("R", x)))
            else:
                p1 = read_phase(meta["p1_le_var"], x, x - 1)
                d1 = read_stack(meta["d1"], x, skip=init[x])
                stays.append((x, "Im", init[x], -1, p1, ("I", ctx.pos[x]), ("M", (x, 1))))
                if not e2:
                    stays.append((x, "G", d1, p1, x + 0.5, ("M", (x, 1)), ("R", x)))
                else:
                    ghv = T(ctx.gh.get(x, 0))
                    extras += int(ghv)
                    p2 = read_phase(ctx.p2g, x, x - 1)
                    d2 = read_stack(ctx.d2g, x)
                    stays.append((x, "GP", d1, p1, p2, ("M", (x, 1)), ("M", (x, 2))))
                    if not ghv:
                        stays.append((x, "G2", d2, p2, x + 0.5, ("M", (x, 2)), ("R", x)))
                    else:
                        p3 = read_phase(ctx.p3, x, x - 1)
                        d3 = read_stack(ctx.d3, x)
                        if not zv:
                            stays.append((x, "GQ", d2, p2, p3, ("M", (x, 2)), ("M", (x, 3))))
                        stays.append((x, "G3", d3, p3, x + 0.5, ("M", (x, 3)), ("R", x)))
    return stays, z_blocks, extras


def pair_violations(stays: Sequence[Tuple]) -> List[Tuple[Tuple, Tuple, int]]:
    by: Dict[int, List[Tuple]] = collections.defaultdict(list)
    for st in stays:
        by[st[2]].append(st)
    out = []
    for s, lst in by.items():
        for a in lst:
            for c in lst:
                if a[0] == c[0] or c[1] in INIT_TYPES:
                    continue
                if a[3] < c[3] < a[4] < c[4]:
                    out.append((a, c, s))
    return out


def height_violations(stays: Sequence[Tuple], S: int, N: int, H: int) -> List[Tuple[int, int, int]]:
    """Return list of (s, p, count) where boundary height at (s, p) exceeds H."""
    vio = []
    by: Dict[int, List[Tuple]] = collections.defaultdict(list)
    for st in stays:
        by[st[2]].append(st)
    for s in range(S):
        lst = by.get(s, [])
        if len(lst) <= H:
            continue
        for p in range(1, N):
            cnt = 0
            for x, t, _, tin, tout, _, _ in lst:
                if t in RELOC_OUT_TYPES:
                    if tin <= p < tout:
                        cnt += 1
                else:
                    if tin <= p <= x:
                        cnt += 1
            if cnt > H:
                vio.append((s, p, cnt))
    return vio


def fix_plan_v8(
    ctx: V8Ctx,
    pm: Sequence[Tuple[int, int, int, int]],
    pin_ranks: bool = False,
    pin_dummy: bool = True,
    p3_as_third_mutant: bool = False,
) -> bool:
    """
    Pin a normalized legal plan pm = [(phase, block, src, dst)] into ctx.cnf using the
    canonical witness assignment α(π). Returns False if the plan violates greedy phase domains
    or exceeds the budget/RMAX representable in ctx.
    """
    cnf = ctx.cnf
    meta = ctx.m
    S, N = ctx.S, ctx.N
    is_bad, mb, init = ctx.is_bad, ctx.mb, ctx.init

    mv: Dict[int, List[Tuple[int, int, int, int]]] = collections.defaultdict(list)
    ph_count: Dict[int, int] = collections.Counter()
    for ph, b, u, v in pm:
        idx_in_ph = ph_count[ph]
        ph_count[ph] += 1
        mv[b].append((ph, u, v, idx_in_ph))

    def setv(var: int, val: bool) -> bool:
        if var > 0:
            cnf.add(var if val else -var)
            return True
        return var == 0 and (not val)

    def pin_phase(tab: Dict[Tuple[int, int], int], x: int, ubp: int, val: int) -> bool:
        if not (1 <= val <= ubp):
            return False
        for p in range(1, ubp):
            cnf.add(tab[(x, p)] if val <= p else -tab[(x, p)])
        return True

    def pin_stack(tab: Dict[Tuple[int, int], int], x: int, dst: int, skip: Optional[int] = None) -> bool:
        if not (0 <= dst < S) or dst == skip:
            return False
        for s in range(S):
            if s != skip:
                cnf.add(tab[(x, s)] if s == dst else -tab[(x, s)])
        return True

    def pin_rk(mv_key: Tuple[int, int], rval: int) -> bool:
        if mv_key not in ctx.RK:
            return True
        if not (0 <= rval < ctx.rmax):
            return False
        vs = ctx.RK[mv_key]
        for t, v in enumerate(vs):
            cnf.add(v if rval <= t else -v)
        return True

    is_v8 = bool(meta.get("is_v8", True))

    for x in range(1, N + 1):
        ms = mv.get(x, [])
        c = len(ms)
        # Domain & chain sanity checks (including small labels like x == 1, 2 with empty order vectors!)
        if x == 1 and c > 0:
            return False
        for j, (ph, u, v, _) in enumerate(ms):
            if not (1 <= ph <= x - 1) or u == v:
                return False
            if j == 0 and u != init[x]:
                return False
            if j > 0 and (u != ms[j - 1][2] or ph < ms[j - 1][0]):
                return False

        if is_bad[x]:
            if c < 1 or ms[0][0] > mb[x]:
                return False
            e1, e2, zv = (c >= 2), (c >= 3), (c >= 4)
            if not setv(meta["ex1"][x], e1):
                return False
            if not setv(meta["ex2"][x], e2):
                return False
            if is_v8 and not setv(ctx.z.get(x, 0), zv):
                return False
            if not pin_phase(meta["p1_le_var"], x, mb[x], ms[0][0]):
                return False
            if not pin_stack(meta["d1"], x, ms[0][2], skip=init[x]):
                return False
            if pin_ranks and not pin_rk((x, 1), ms[0][3]):
                return False
            if e1:
                if not pin_phase(meta["p2_le_var"], x, x - 1, ms[1][0]):
                    return False
                if not pin_stack(meta["d2"], x, ms[1][2]):
                    return False
                if pin_ranks and not pin_rk((x, 2), ms[1][3]):
                    return False
            if is_v8:
                if e2:
                    m_last = ms[2] if p3_as_third_mutant else ms[-1]
                    if not pin_phase(ctx.p3, x, x - 1, m_last[0]):
                        return False
                    if not pin_stack(ctx.d3, x, m_last[2]):
                        return False
                    if pin_ranks and not pin_rk((x, 3), m_last[3]):
                        return False
                elif pin_dummy and x in ctx.v8_E:
                    if not pin_phase(ctx.p3, x, x - 1, x - 1):
                        return False
                    if not pin_stack(ctx.d3, x, init[x]):
                        return False
        else:
            e1, e2, ghv, zv = (c >= 1), (c >= 2), (c >= 3), (c >= 4)
            if not setv(meta["ex1"][x], e1):
                return False
            if not setv(meta["ex2"][x], e2):
                return False
            if x in ctx.gh:
                if not setv(ctx.gh[x], ghv):
                    return False
            elif ghv:
                return False
            if is_v8 and not setv(ctx.z.get(x, 0), zv):
                return False
            if e1:
                if not pin_phase(meta["p1_le_var"], x, x - 1, ms[0][0]):
                    return False
                if not pin_stack(meta["d1"], x, ms[0][2], skip=init[x]):
                    return False
                if pin_ranks and not pin_rk((x, 1), ms[0][3]):
                    return False
            if e2:
                if not pin_phase(ctx.p2g, x, x - 1, ms[1][0]):
                    return False
                if not pin_stack(ctx.d2g, x, ms[1][2]):
                    return False
                if pin_ranks and not pin_rk((x, 2), ms[1][3]):
                    return False
            if is_v8:
                if ghv:
                    m_last = ms[2] if p3_as_third_mutant else ms[-1]
                    if not pin_phase(ctx.p3, x, x - 1, m_last[0]):
                        return False
                    if not pin_stack(ctx.d3, x, m_last[2]):
                        return False
                    if pin_ranks and not pin_rk((x, 3), m_last[3]):
                        return False
                elif pin_dummy and x in ctx.v8_E:
                    if not pin_phase(ctx.p3, x, x - 1, x - 1):
                        return False
                    if not pin_stack(ctx.d3, x, init[x]):
                        return False
    return True


# ---------------------------------------------------------------------------
# Ghost-Aware Exact Within-Phase Ordering Oracle
# ---------------------------------------------------------------------------

def _at_most_k_seq(lits: Sequence[int], k: int, next_var_fn, hard: List[List[int]], sel_neg: int) -> None:
    """Pure-Python Sinz sequential counter for sum(lits) <= k guarded by sel_neg."""
    n = len(lits)
    if k < 0:
        hard.append([sel_neg])
        return
    if k == 0:
        for x in lits:
            hard.append([-x, sel_neg])
        return
    if k >= n:
        return
    s = [[next_var_fn() for _ in range(k)] for _ in range(n - 1)]
    hard.append([-lits[0], s[0][0], sel_neg])
    for j in range(1, k):
        hard.append([-s[0][j], sel_neg])
    for i in range(1, n - 1):
        hard.append([-lits[i], s[i][0], sel_neg])
        hard.append([-s[i - 1][0], s[i][0], sel_neg])
        for j in range(1, k):
            hard.append([-lits[i], -s[i - 1][j - 1], s[i][j], sel_neg])
            hard.append([-s[i - 1][j], s[i][j], sel_neg])
        hard.append([-lits[i], -s[i - 1][k - 1], sel_neg])
    hard.append([-lits[n - 1], -s[n - 2][k - 1], sel_neg])


def _cadical_solve_raw(nvars: int, hard: Sequence[Sequence[int]], assumed_true: Sequence[int], timeout: int = 30) -> Tuple[bool, Set[int]]:
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as tf:
        p = Path(tf.name)
        tf.write(f"p cnf {nvars} {len(hard) + len(assumed_true)}\n")
        for cl in hard:
            tf.write(" ".join(map(str, cl)) + " 0\n")
        for a in assumed_true:
            tf.write(f"{a} 0\n")
    try:
        r = subprocess.run([str(CADICAL), "-q", "--compact=0", str(p)], capture_output=True, text=True, timeout=timeout)
        if r.returncode == 10:
            pos: Set[int] = set()
            for ln in r.stdout.splitlines():
                if ln.startswith("v"):
                    for tk in ln.split()[1:]:
                        val = int(tk)
                        if val > 0:
                            pos.add(val)
            return True, pos
        return False, set()
    finally:
        p.unlink(missing_ok=True)


def _quickxplain_mus(nvars: int, hard: Sequence[Sequence[int]], cands: List[int]) -> List[int]:
    """Find one minimal unsatisfiable subset of `cands` using QuickXplain over subprocess CaDiCaL."""
    def is_sat(sels: Sequence[int]) -> bool:
        ok, _ = _cadical_solve_raw(nvars, hard, sels)
        return ok

    def qx(bg: List[int], delta: List[int], c: List[int]) -> List[int]:
        if delta and not is_sat(bg):
            return []
        if len(c) == 1:
            return c
        mid = len(c) // 2
        c1, c2 = c[:mid], c[mid:]
        d2 = qx(bg + c1, c1, c2)
        d1 = qx(bg + d2, d2, c1)
        return d1 + d2

    if is_sat(cands):
        return []
    return qx([], [], list(cands))


def oracle_v8(
    stacks: Sequence[Sequence[int]],
    H: int,
    stays: Sequence[Tuple],
    z_blocks: Sequence[int],
    max_cores: int = 60,
):
    """
    Ghost-aware exact within-phase ordering oracle operating directly on decoded closed stays.

    Returns:
      - ('REAL', seq)          ONLY if z_blocks is empty AND full LIFO+HEIGHT is SAT AND physical replay passes
      - ('PARTIAL_SAT', z_bl)  if z_blocks is non-empty AND closed-stay LIFO+HEIGHT is SAT
      - ('CORES', cores)       list of (core_items, blocks_set) where each core_item is
                               ('LIFO', s, a_stay, c_stay) or ('HEIGHT', s, mv_key, phase)
    """
    # Collect distinct move occurrences from closed stays
    mv_phase: Dict[Tuple[int, int], int] = {}
    mv_src: Dict[Tuple[int, int], int] = {}
    mv_dst: Dict[Tuple[int, int], int] = {}
    stays_by_s: Dict[int, List[Tuple]] = collections.defaultdict(list)

    for st in stays:
        x, t, s, tin, tout, in_ev, out_ev = st
        stays_by_s[s].append(st)
        if in_ev[0] == "M":
            mk = in_ev[1]
            mv_phase[mk] = int(tin)
            mv_dst[mk] = s
        if out_ev[0] == "M":
            mk = out_ev[1]
            mv_phase[mk] = int(tout)
            mv_src[mk] = s

    moves_list = sorted(mv_phase.keys(), key=lambda mk: (mv_phase[mk], mk[0], mk[1]))
    mk_to_id = {mk: i for i, mk in enumerate(moves_list)}
    byph: Dict[int, List[int]] = collections.defaultdict(list)
    for i, mk in enumerate(moves_list):
        byph[mv_phase[mk]].append(i)

    nv = [0]

    def new_v() -> int:
        nv[0] += 1
        return nv[0]

    ov: Dict[Tuple[int, int], int] = {}
    hard: List[List[int]] = []
    for p, ids in byph.items():
        for i, j in itertools.combinations(ids, 2):
            ov[(i, j)] = new_v()

    def o(i: int, j: int) -> int:
        return ov[(i, j)] if i < j else -ov[(j, i)]

    # Transitivity within each phase
    for p, ids in byph.items():
        for i, j, l in itertools.permutations(ids, 3):
            hard.append([-o(i, j), -o(j, l), o(i, l)])

    # Same-phase block chain order (m1 < m2, m2 < m_last even across z gap!)
    by_blk: Dict[int, List[Tuple[int, int]]] = collections.defaultdict(list)
    for mk in moves_list:
        by_blk[mk[0]].append(mk)
    for x, mks in by_blk.items():
        mks.sort(key=lambda m: m[1])
        for m1, m2 in zip(mks, mks[1:]):
            if mv_phase[m1] == mv_phase[m2]:
                hard.append([o(mk_to_id[m1], mk_to_id[m2])])

    def tk(ev: Tuple) -> float:
        if ev[0] == "I":
            return -1.0
        if ev[0] == "M":
            return float(mv_phase[ev[1]])
        return float(ev[1]) + 0.5

    def before(e1: Tuple, e2: Tuple):
        if e1 == e2:
            return "F"
        if e1[0] == "I" and e2[0] == "I":
            return "T" if e1[1] < e2[1] else "F"
        t1, t2 = tk(e1), tk(e2)
        if t1 != t2:
            return "T" if t1 < t2 else "F"
        return o(mk_to_id[e1[1]], mk_to_id[e2[1]])

    soft_lifo: Dict[int, Tuple[Tuple, Set[int]]] = {}
    soft_height: Dict[int, Tuple[Tuple, Set[int]]] = {}

    # Soft LIFO constraints over closed stays
    for s in range(len(stacks)):
        for a, c in itertools.permutations(stays_by_s[s], 2):
            if a[0] == c[0]:
                continue
            ls = [before(a[5], c[5]), before(c[5], a[6]), before(a[6], c[6])]
            if "F" in ls:
                continue
            sel = new_v()
            hard.append([-l for l in ls if l != "T"] + [-sel])
            soft_lifo[sel] = (("LIFO", s, a, c), {a[0], c[0]})

    # Soft arrival-moment height constraints (sound lower bound on residents before push)
    for mk in moves_list:
        if mk not in mv_dst:
            continue
        s = mv_dst[mk]
        pres: List[int] = []
        const = 0
        blk: Set[int] = {mk[0]}
        ev_m = ("M", mk)
        for st in stays_by_s[s]:
            if st[5] == ev_m:
                continue
            b1 = before(st[5], ev_m)
            b2 = before(ev_m, st[6])
            if "F" in (b1, b2):
                continue
            blk.add(st[0])
            if b1 == "T" and b2 == "T":
                const += 1
                continue
            aux = new_v()
            hard.append([aux] + [-l for l in (b1, b2) if l != "T"])
            pres.append(aux)
        cap = H - 1 - const
        if cap < 0:
            sel = new_v()
            hard.append([-sel])
            soft_height[sel] = (("HEIGHT", s, mk, mv_phase[mk]), blk)
        elif len(pres) > cap:
            sel = new_v()
            _at_most_k_seq(pres, cap, new_v, hard, -sel)
            soft_height[sel] = (("HEIGHT", s, mk, mv_phase[mk]), blk)

    soft_all = dict(soft_lifo)
    soft_all.update(soft_height)

    # Check if pysat Cadical153 is available for fast incremental assumption solving
    use_pysat = False
    try:
        from pysat.solvers import Cadical153  # type: ignore
        use_pysat = True
    except ImportError:
        Cadical153 = None  # type: ignore

    def build_seq(pos_model: Set[int]) -> List[Tuple[int, int, int, int, str]]:
        seq = []
        for p in sorted(byph):
            ids = byph[p]
            rk = {
                i: sum(1 for j in ids if j != i and ((o(j, i) > 0) == (abs(o(j, i)) in pos_model)))
                for i in ids
            }
            for i in sorted(ids, key=rk.get):
                mk = moves_list[i]
                seq.append((p, mk[0], mv_src[mk], mv_dst[mk], f"M{mk[1]}"))
        return seq

    if use_pysat:
        sol = Cadical153(bootstrap_with=hard)
        all_sels = list(soft_all.keys())
        if sol.solve(assumptions=all_sels):
            pos_m = {l for l in sol.get_model() if l > 0}
            sol.delete()
            if z_blocks:
                return "PARTIAL_SAT", list(z_blocks)
            seq = build_seq(pos_m)
            replay_ordered(stacks, H, seq)
            return "REAL", seq

        # First extract pure LIFO cores (100% liftable to Cut), then mixed/height cores
        cores = []
        for pool in (list(soft_lifo.keys()), list(soft_all.keys())):
            active = list(pool)
            while len(cores) < max_cores and not sol.solve(assumptions=active):
                core = list(sol.get_core())
                i = 0
                while i < len(core):
                    trial = core[:i] + core[i + 1 :]
                    if not sol.solve(assumptions=trial):
                        c2 = set(sol.get_core() or trial)
                        core = [c for c in trial if c in c2]
                    else:
                        i += 1
                ds = [soft_all[c][0] for c in core]
                blk = set().union(*(soft_all[c][1] for c in core))
                cores.append((ds, blk))
                cs = set(core)
                active = [a for a in active if a not in cs]
            if cores:
                break
        sol.delete()
        return "CORES", cores

    # Zero-dependency fallback: subprocess CaDiCaL + QuickXplain MUS extraction
    ok_all, pos_m = _cadical_solve_raw(nv[0], hard, list(soft_all.keys()))
    if ok_all:
        if z_blocks:
            return "PARTIAL_SAT", list(z_blocks)
        seq = build_seq(pos_m)
        replay_ordered(stacks, H, seq)
        return "REAL", seq

    cores = []
    # Try LIFO-only first so we prioritize pure LIFOxK cores that lift directly into exact-time Cuts
    for pool in (list(soft_lifo.keys()), list(soft_all.keys())):
        active = list(pool)
        while len(cores) < min(max_cores, 12):
            mus = _quickxplain_mus(nv[0], hard, active)
            if not mus:
                break
            ds = [soft_all[c][0] for c in mus]
            blk = set().union(*(soft_all[c][1] for c in mus))
            cores.append((ds, blk))
            ms_set = set(mus)
            active = [a for a in active if a not in ms_set]
        if cores:
            break
    return "CORES", cores


def core_kind(ds: Sequence[Tuple]) -> str:
    nl = sum(1 for d in ds if d[0] == "LIFO")
    nh = len(ds) - nl
    if nl == 0:
        return "HEIGHT"
    if nh > 0:
        return "MIXED"
    return f"LIFOx{nl}"


# ---------------------------------------------------------------------------
# SAT Solver & Dual/Triple LRAT Certification Helpers
# ---------------------------------------------------------------------------

def solve_cnf_model(cnf_path: Path, timeout: int = 600) -> Tuple[int, Dict[int, bool], float]:
    t0 = time.time()
    try:
        r = subprocess.run([str(CADICAL), "-q", "--compact=0", str(cnf_path)], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return -1, {}, time.time() - t0
    m: Dict[int, bool] = {}
    if r.returncode == 10:
        for ln in r.stdout.splitlines():
            if ln.startswith("v"):
                for tk in ln.split()[1:]:
                    v = int(tk)
                    if v:
                        m[abs(v)] = v > 0
    return r.returncode, m, time.time() - t0


def solve_cnf_status(cnf_path: Path, timeout: int = 600) -> Tuple[str, float]:
    t0 = time.time()
    try:
        r = subprocess.run([str(CADICAL), "-q", "-n", str(cnf_path)], capture_output=True, text=True, timeout=timeout)
        st = {10: "SAT", 20: "UNSAT"}.get(r.returncode, f"RC_{r.returncode}")
        return st, time.time() - t0
    except subprocess.TimeoutExpired:
        return "TIMEOUT", time.time() - t0


def certify_unsat_lrat(cnf_path: Path, lrat_path: Path, timeout_sec: int = 1800) -> dict:
    """
    Emit ASCII LRAT via CaDiCaL --lrat --no-binary and check with:
      1) standalone C `lrat_verify`
      2) upstream `drat-trim/lrat-check`
      3) optional `cake_lpr` if installed
    """
    v5 = load_v5()
    res = v5.run_cadical_dual_lrat(cnf_path, lrat_path, timeout_sec=timeout_sec, check_upstream=True)
    res["dual_verified"] = bool(res.get("status") == "UNSAT" and res.get("upstream_lrat_check_ok") is True)
    cake = find_cake_lpr()
    res["cake_lpr_path"] = str(cake) if cake else None
    res["cake_lpr_ok"] = None
    if cake and res["dual_verified"] and lrat_path.exists():
        env = dict(os.environ, CML_HEAP_SIZE="12000", CML_STACK_SIZE="2000")
        t0 = time.time()
        p = subprocess.run([str(cake), str(cnf_path), str(lrat_path)], capture_output=True, text=True, env=env, timeout=max(300, timeout_sec))
        out = (p.stdout + "\n" + p.stderr).strip()
        ok = (p.returncode == 0) and ("s VERIFIED UNSAT" in out)
        res["cake_lpr_ok"] = ok
        res["cake_lpr_sec"] = round(time.time() - t0, 2)
        res["cake_lpr_msg"] = out.splitlines()[-1][:120] if out else ""
        if not ok:
            raise RuntimeError(f"cake_lpr FAILED on {cnf_path.name}: {res['cake_lpr_msg']}")
    res["triple_verified"] = bool(res["dual_verified"] and res["cake_lpr_ok"] is True)
    return res


# ---------------------------------------------------------------------------
# Full v8 CEGAR Driver (Single k)
# ---------------------------------------------------------------------------

def solve_v8_cegar(
    iid: str,
    stacks: Sequence[Sequence[int]],
    H: int,
    k: int,
    max_rounds: int = 40,
    round_timeout: int = 600,
    wall_cap: int = 1800,
    lrat_timeout: int = 1800,
    rmax: Optional[int] = None,
    warm_keys_path: Optional[Path] = None,
    static_tr: bool = True,
    eager_height: bool = False,
    use_rank_arcs: bool = True,
    use_exact_cuts: bool = True,
    certify_lrat: bool = True,
    sol_path: Optional[Path] = None,
    out_dir: Optional[Path] = None,
    verbose: bool = True,
) -> dict:
    t_start = time.time()
    lb1 = compute_lb1(stacks)
    sound_rmax_val = lb1 + k
    eff_rmax = sound_rmax_val if rmax is None else int(rmax)
    is_sound_rmax = eff_rmax >= sound_rmax_val

    cnf, meta = encode_v8(stacks, H, k)
    ctx = V8Ctx(cnf, meta, stacks, rmax=eff_rmax)

    h_cl_init = ctx.add_height_all(H) if eager_height else 0
    tr_fam, tr_cl = ctx.add_static_tr() if static_tr else (0, 0)

    warm_loaded = 0
    if warm_keys_path and warm_keys_path.exists():
        kd = json.loads(warm_keys_path.read_text())
        for tup in kd.get("keys", kd.get("pairs", [])):
            a, tA, c, tC, s = int(tup[0]), str(tup[1]), int(tup[2]), str(tup[3]), int(tup[4])
            if ctx.add_pair(a, tA, c, tC, s):
                warm_loaded += 1

    if verbose:
        print(
            f"[v8 {iid} k={k} <= {lb1+k}] S={ctx.S} N={ctx.N} H={H} lb1={lb1} RMAX={eff_rmax} "
            f"(sound={is_sound_rmax}) vars={cnf.nvars} cl={len(cnf.clauses)} tr=({tr_fam},{tr_cl}) warm_pairs={warm_loaded}",
            flush=True,
        )

    rounds_log: List[dict] = []
    status = "MAX_ROUNDS_REACHED"
    real_plan = None
    last_diag = None

    with tempfile.TemporaryDirectory(prefix=f"v8_{iid}_k{k}_") as td:
        tdp = Path(td)
        cnf_p = tdp / f"v8_{iid}_k{k}.cnf"

        for rnd in range(1, max_rounds + 1):
            rem = wall_cap - (time.time() - t_start)
            if rem <= 5:
                status = "WALL_CAP_REACHED"
                break
            to_this = max(5, min(round_timeout, int(rem)))
            write_dimacs(cnf, cnf_p)
            rc, m, sec = solve_cnf_model(cnf_p, timeout=to_this)

            if rc == 20:
                status = "UNSAT" if is_sound_rmax else "DIAGNOSTIC_UNSAT_UNSOUND_RMAX"
                rounds_log.append({
                    "round": rnd, "status": status, "sec": round(sec, 2),
                    "pairs": len(ctx.pair_keys), "heights": len(ctx.height_keys),
                    "rank_arcs": len(ctx.rank_arc_keys), "lifo_cuts": len(ctx.lifo_cut_keys),
                    "vars": cnf.nvars, "clauses": len(cnf.clauses),
                })
                if verbose:
                    print(
                        f"  R{rnd:02d} {status} {sec:.1f}s pairs={len(ctx.pair_keys)} "
                        f"h={len(ctx.height_keys)} arcs={len(ctx.rank_arc_keys)} "
                        f"cuts={len(ctx.lifo_cut_keys)} cl={len(cnf.clauses)}",
                        flush=True,
                    )
                break
            if rc != 10:
                status = "ROUND_TIMEOUT" if rc == -1 else f"RC_{rc}"
                rounds_log.append({"round": rnd, "status": status, "sec": round(sec, 2)})
                if verbose:
                    print(f"  R{rnd:02d} {status} {sec:.1f}s", flush=True)
                break

            stays, z_blocks, extras = decode_v8(m, ctx)

            # 1. Lazy V8-N pair nesting
            p_vio = pair_violations(stays)
            p_new = 0
            p_cl = 0
            for a, c, s in p_vio:
                key = (a[0], a[1], c[0], c[1], s)
                if key in ctx.pair_keys:
                    continue
                added_c = ctx.add_pair(a[0], a[1], c[0], c[1], s)
                if added_c:
                    p_new += 1
                    p_cl += added_c

            # 2. Lazy V8-H boundary height (with Astra #2b p <= x filter)
            h_vio = height_violations(stays, ctx.S, ctx.N, H)
            h_new = 0
            h_cl = 0
            for s, p, _cnt in h_vio:
                if (s, p) not in ctx.height_keys:
                    h_cl += ctx.add_height_boundary(H, s, p)
                    h_new += 1

            # 3. Lazy rank arcs (a, b, c) + chain arcs
            a_new, a_cl = ctx.add_rank_arcs_from_stays(stays) if use_rank_arcs else (0, 0)

            # 4. Ghost-aware oracle on EVERY model (z-blocks contribute closed stays only)
            o_verdict, o_res = oracle_v8(stacks, H, stays, z_blocks)
            c_new = 0
            c_cl = 0
            core_summary: Dict[str, int] = {}

            if o_verdict == "REAL":
                real_plan = o_res
                status = "REAL_PLAN"
                rounds_log.append({
                    "round": rnd, "status": "REAL_PLAN", "sec": round(sec, 2),
                    "relocations": len(o_res), "extras": extras, "z_blocks": [],
                })
                if verbose:
                    print(f"  R{rnd:02d} REAL_PLAN {sec:.1f}s relocations={len(o_res)} (<= {lb1+k})", flush=True)
                break
            elif o_verdict == "CORES":
                kc = collections.Counter(core_kind(ds) for ds, _ in o_res)
                core_summary = dict(kc)
                if use_exact_cuts:
                    for ds, _blk in o_res:
                        for item in ds:
                            if item[0] == "LIFO":
                                _, s_c, a_st, c_st = item
                                key_c = (a_st[0], a_st[1], c_st[0], c_st[1], s_c)
                                if key_c not in ctx.lifo_cut_keys:
                                    added_c = ctx.add_exact_lifo_cut(a_st[0], a_st[1], c_st[0], c_st[1], s_c)
                                    if added_c:
                                        c_new += 1
                                        c_cl += added_c

            last_diag = {
                "extras": extras,
                "z_blocks": z_blocks,
                "oracle_verdict": o_verdict,
                "core_kinds": core_summary,
            }
            rounds_log.append({
                "round": rnd, "status": "SAT", "sec": round(sec, 2),
                "extras": extras, "z_blocks": z_blocks,
                "p_new": p_new, "h_new": h_new, "a_new": a_new, "c_new": c_new,
                "added_cl": p_cl + h_cl + a_cl + c_cl,
                "oracle_verdict": o_verdict, "core_kinds": core_summary,
            })
            if verbose:
                print(
                    f"  R{rnd:02d} SAT {sec:.1f}s ex={extras} z={z_blocks} "
                    f"+p={p_new} +h={h_new} +arc={a_new} +cut={c_new} "
                    f"(+{p_cl+h_cl+a_cl+c_cl} cl) oracle={o_verdict} {core_summary}",
                    flush=True,
                )

            if p_new == 0 and h_new == 0 and a_new == 0 and c_new == 0:
                status = "STALLED_ON_Z_GHOST" if z_blocks else ("STALLED_ON_HEIGHT_OR_MIXED" if o_verdict == "CORES" else "STALLED_UNKNOWN")
                break

        result = {
            "schema": "v8_ghost_rankl_result_v1",
            "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "iid": iid,
            "S": ctx.S,
            "N": ctx.N,
            "H": H,
            "lb1": lb1,
            "k": k,
            "ub_tested": lb1 + k,
            "rmax": eff_rmax,
            "sound_rmax": is_sound_rmax,
            "status": status,
            "wall_sec": round(time.time() - t_start, 2),
            "rounds": len(rounds_log),
            "vars": cnf.nvars,
            "clauses": len(cnf.clauses),
            "counts": {
                "init_height_clauses": h_cl_init,
                "static_tr_families": tr_fam,
                "static_tr_clauses": tr_cl,
                "warm_pairs": warm_loaded,
                "pair_families": len(ctx.pair_keys_order),
                "height_boundaries": len(ctx.height_keys_order),
                "rank_arcs": len(ctx.rank_arc_keys_order),
                "lifo_cuts": len(ctx.lifo_cut_keys_order),
            },
            "last_diag": last_diag,
            "rounds_log": rounds_log,
            "lrat": None,
            "pos_ctrl_k_ub": None,
        }

        if real_plan is not None and out_dir is not None:
            out_dir.mkdir(parents=True, exist_ok=True)
            rp = out_dir / f"v8_realplan_{iid}_k{k}.json"
            rp.write_text(json.dumps({"iid": iid, "k": k, "relocations": len(real_plan), "plan": real_plan}, indent=2) + "\n")
            result["real_plan_file"] = rp.name

        if status == "UNSAT" and certify_lrat:
            # Clean regeneration from frozen v5 + v8 static + recorded lazy keys
            cnf_reg, meta_reg = encode_v8(stacks, H, k)
            ctx_reg = V8Ctx(cnf_reg, meta_reg, stacks, rmax=eff_rmax)
            if eager_height:
                ctx_reg.add_height_all(H)
            if static_tr:
                ctx_reg.add_static_tr()
            for key in ctx.pair_keys_order:
                ctx_reg.add_pair(*key)
            for s, p in ctx.height_keys_order:
                ctx_reg.add_height_boundary(H, s, p)
            for ak, px, py in ctx.rank_arc_keys_order:
                ctx_reg.add_rank_arc(ak, px, py)
            for key in ctx.lifo_cut_keys_order:
                ctx_reg.add_exact_lifo_cut(*key)
            write_dimacs(cnf_reg, cnf_p)
            cnf_sha = sha256_file(cnf_p)

            lrat_p = tdp / f"v8_{iid}_k{k}.lrat"
            lrat_res = certify_unsat_lrat(cnf_p, lrat_p, timeout_sec=lrat_timeout)
            lrat_res["cnf_sha256"] = cnf_sha
            lrat_res["cnf_regenerated_clean"] = True
            result["lrat"] = lrat_res

            # Incumbent positive control at k_ub with ALL accumulated families if sol_path provided
            if sol_path is not None and sol_path.exists():
                pm_file, pm_greedy, ub = parse_sol(stacks, H, sol_path)
                k_ub = ub - lb1
                cnf_pc, meta_pc = encode_v8(stacks, H, k_ub)
                ctx_pc = V8Ctx(cnf_pc, meta_pc, stacks, rmax=lb1 + k_ub)
                if eager_height:
                    ctx_pc.add_height_all(H)
                if static_tr:
                    ctx_pc.add_static_tr()
                for key in ctx.pair_keys_order:
                    ctx_pc.add_pair(*key)
                for s, p in ctx.height_keys_order:
                    ctx_pc.add_height_boundary(H, s, p)
                for ak, px, py in ctx.rank_arc_keys_order:
                    ctx_pc.add_rank_arc(ak, px, py)
                for key in ctx.lifo_cut_keys_order:
                    ctx_pc.add_exact_lifo_cut(*key)
                rep = fix_plan_v8(ctx_pc, pm_greedy, pin_ranks=True)
                pc_p = tdp / f"v8_posctl_{iid}_kub{k_ub}.cnf"
                write_dimacs(cnf_pc, pc_p)
                pc_st, pc_sec = solve_cnf_status(pc_p, timeout=600) if rep else ("NOT_REPRESENTABLE", 0.0)
                pc_ok = bool(rep and pc_st == "SAT")
                result["pos_ctrl_k_ub"] = {
                    "ub": ub, "k_ub": k_ub, "sol_file": str(sol_path),
                    "representable": rep, "status": pc_st, "sec": round(pc_sec, 2), "ok": pc_ok,
                }
                if not pc_ok:
                    raise RuntimeError(f"HARD KILL: v8 positive control FAILED on {iid} k_ub={k_ub}: {result['pos_ctrl_k_ub']}")

            if out_dir is not None:
                out_dir.mkdir(parents=True, exist_ok=True)
                cnf_gz = out_dir / f"v8_{iid}_k{k}.cnf.gz"
                with cnf_p.open("rb") as sf, gzip.open(cnf_gz, "wb", compresslevel=6) as df:
                    shutil.copyfileobj(sf, df, length=1 << 20)
                lrat_gz = out_dir / f"v8_{iid}_k{k}.lrat.gz"
                if lrat_p.exists():
                    with lrat_p.open("rb") as sf, gzip.open(lrat_gz, "wb", compresslevel=1) as df:
                        shutil.copyfileobj(sf, df, length=1 << 20)
                keys_p = out_dir / f"keys_v8_{iid}_k{k}.json"
                keys_p.write_text(json.dumps({
                    "iid": iid, "k": k, "rmax": eff_rmax,
                    "pairs": [list(x) for x in ctx.pair_keys_order],
                    "heights": [list(x) for x in ctx.height_keys_order],
                    "rank_arcs": [[ak, list(px), list(py)] for ak, px, py in ctx.rank_arc_keys_order],
                    "lifo_cuts": [list(x) for x in ctx.lifo_cut_keys_order],
                }, indent=1) + "\n")
                result["artifacts"] = {
                    "cnf_gz": cnf_gz.name,
                    "lrat_gz": lrat_gz.name if lrat_gz.exists() else None,
                    "keys_json": keys_p.name,
                }
            lrat_p.unlink(missing_ok=True)

        if out_dir is not None:
            out_dir.mkdir(parents=True, exist_ok=True)
            res_p = out_dir / f"result_v8_{iid}_k{k}.json"
            res_p.write_text(json.dumps(result, indent=2) + "\n")

    return result


def default_sol_for(iid: str) -> Optional[Path]:
    name = iid.replace("-", "_", 1)
    # Caserta format 10-6-2 -> 10-6_2_H+2.sol
    parts = iid.split("-")
    if len(parts) == 3:
        sol_name = f"{parts[0]}-{parts[1]}_{parts[2]}_H+2.sol"
        best = None
        best_rel = 10**9
        for d in (SOL_DIR_H1, SOL_DIR_H2):
            p = d / sol_name
            if p.exists():
                for ln in p.read_text().splitlines()[:5]:
                    if ln.startswith("RELOCATIONS "):
                        rel = int(ln.split()[1])
                        if rel < best_rel:
                            best_rel = rel
                            best = p
        return best
    return None


def main() -> int:
    ap = argparse.ArgumentParser(description="v8 Ghost-Closing + Sound-RMAX Rank U-BRP Solver")
    ap.add_argument("iid", help="Caserta instance ID, e.g. 10-6-2")
    ap.add_argument("k", type=int, help="Excess budget k (tests relocations <= lb1 + k)")
    ap.add_argument("--H", type=int, default=None, help="Stack height cap (default: max_init_h + 2)")
    ap.add_argument("--rmax", type=int, default=None, help="Rank ladder width (default: sound lb1 + k)")
    ap.add_argument("--max-rounds", type=int, default=40)
    ap.add_argument("--round-timeout", type=int, default=600)
    ap.add_argument("--wall-cap", type=int, default=1800)
    ap.add_argument("--lrat-timeout", type=int, default=1800)
    ap.add_argument("--warm-keys", type=Path, default=None)
    ap.add_argument("--no-static-tr", action="store_true")
    ap.add_argument("--eager-height", action="store_true")
    ap.add_argument("--no-rank-arcs", action="store_true")
    ap.add_argument("--no-exact-cuts", action="store_true")
    ap.add_argument("--no-lrat", action="store_true")
    ap.add_argument("--sol", type=Path, default=None, help="Incumbent .sol for k_ub positive control")
    ap.add_argument("--out-dir", type=Path, default=Path(__file__).resolve().parent / "runs")
    args = ap.parse_args()

    dat = DATA_DIR / f"data{args.iid}.dat"
    stacks = load_caserta(dat)
    H = (max(map(len, stacks)) + 2) if args.H is None else args.H
    sol_p = args.sol if args.sol is not None else default_sol_for(args.iid)

    res = solve_v8_cegar(
        iid=args.iid,
        stacks=stacks,
        H=H,
        k=args.k,
        max_rounds=args.max_rounds,
        round_timeout=args.round_timeout,
        wall_cap=args.wall_cap,
        lrat_timeout=args.lrat_timeout,
        rmax=args.rmax,
        warm_keys_path=args.warm_keys,
        static_tr=not args.no_static_tr,
        eager_height=args.eager_height,
        use_rank_arcs=not args.no_rank_arcs,
        use_exact_cuts=not args.no_exact_cuts,
        certify_lrat=not args.no_lrat,
        sol_path=sol_p,
        out_dir=args.out_dir,
        verbose=True,
    )
    print(json.dumps({k: v for k, v in res.items() if k != "rounds_log"}, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
