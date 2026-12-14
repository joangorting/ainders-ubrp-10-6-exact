#!/usr/bin/env python3
"""
Bold Experiment — Rung 1b (per Fable #1833 & Anton #1835):
Sound B+k Phase-Boundary SAT Relaxation (k >= 1 extra relocations beyond LB1)
with NON-EMPTY lrat_verify-checked LRAT proofs.

Exact mathematical soundness (0 false UNSATs):
  For any legal U-BRP plan of <= LB1 + k relocations under height cap max_h:
  - Partition {1..N} into Bad_0 (|Bad_0| = LB1) and Good_0 = {1..N} \\ Bad_0.
  - Let ex(x) in {0,1} indicate whether block x undergoes an extra relocation
    (>= 2 relocations for x in Bad_0; >= 1 relocation for x in Good_0).
  - Exact necessary slack bound: sum_{x=1..N} ex(x) <= k.
  - Every b in Bad_0 MUST still leave its initial stack s_0(b) at some first
    relocation phase p(b) in {1..m(b)}, respecting source-stack LIFO p(b_up) <= p(b_low),
    to some first destination stack d(b) != s_0(b).
  - Clauses guarded cleanly by ex(*):
      1) Good_0 non-blocking: (~ex(b) & ~ex(g) & dest(b,s)) => p(b) > g   (for g in Good_0(s), g < b)
      2) Initial Bad_0 non-blocking (unconditional on b'):
         - b' in Bad_0(s), b' < b: (~ex(b) & dest(b,s)) => p(b') <= p(b)
         - b' in Bad_0(s), b' > b: (~ex(b) & dest(b,s) & p(b') <= b) => p(b') <= p(b)
      3) Pairwise relocated non-blocking (O(S*B*N) prefix-OR):
         for b1 < b2 both in by_dest[s]: (~ex(b1) & ~ex(b2) & dest(b1,s) & dest(b2,s))
         forbids p(b1) < p(b2) <= b1.
      4) Phase-boundary height bound (100% necessary at every boundary p=1..N-1):
         |{g in Good_0(s): g > p & ~ex(g)}| + |{bp in Bad_0(s): p(bp) > p}|
         + |{b in by_dest[s]: ~ex(b) & dest(b,s) & p(b) <= p < b}| <= max_h.
      5) Cardinality: sum_{x=1..N} ex(x) <= k.
  Notice: NEVER emits a raw empty clause in the CNF; every UNSAT proof requires real
  CDCL/LRAT reasoning (non-empty proof bytes, steps >= 1) checked by lrat_verify!
"""

from __future__ import annotations

import hashlib
import json
import random
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Optional, Tuple

BASE = Path("/Users/projectfrits/math-lab-gemini/work/autostore-ubrp")
BOLD = BASE / "bold_sat_bk"
CADICAL = BOLD / "tools/cadical/build/cadical"
LRAT_VERIFY = BOLD / "lrat_verify"

sys.path.insert(0, str(BOLD))
import ubrp_bold_rungs as ub  # noqa: E402


def encode_bk_phase_cnf(
    stacks: List[List[int]],
    max_h: int,
    k: int,
    height_stride: int = 1,
    dense_prefix: int = 40,
) -> Tuple[ub.CNFBuilder, dict]:
    S = len(stacks)
    N = sum(len(st) for st in stacks)
    cnf = ub.CNFBuilder()

    bad_blocks: List[int] = []
    good_blocks: List[int] = []
    good_in_stack: List[List[int]] = [[] for _ in range(S)]
    bad_in_stack: List[List[int]] = [[] for _ in range(S)]
    init_stack: Dict[int, int] = {}
    min_below: Dict[int, int] = {}
    bad_above_bad: List[Tuple[int, int]] = []

    for s, st in enumerate(stacks):
        if not st:
            continue
        running_min = st[0]
        seen_bad_below: List[int] = []
        for idx, b in enumerate(st):
            init_stack[b] = s
            if idx == 0 or b < running_min:
                running_min = b
                good_blocks.append(b)
                good_in_stack[s].append(b)
            else:
                bad_blocks.append(b)
                bad_in_stack[s].append(b)
                min_below[b] = running_min
                for b_low in seen_bad_below:
                    bad_above_bad.append((b, b_low))
                seen_bad_below.append(b)

    # Exempt variables ex[x] for every block x in 1..N
    ex: Dict[int, int] = {x: cnf.new_var() for x in range(1, N + 1)}

    # Order encoding of first relocation phase p(b) in 1..m(b) for b in Bad_0
    le: Dict[Tuple[int, int], int] = {}
    for b in bad_blocks:
        mb = min_below[b]
        for p in range(1, mb):
            le[(b, p)] = cnf.new_var()
        for p in range(1, mb - 1):
            cnf.add(-le[(b, p)], le[(b, p + 1)])

    def p_le(b: int, v: int) -> int:
        if v <= 0:
            return 0
        if v >= min_below[b]:
            return -999999999
        return le[(b, v)]

    def p_gt(b: int, v: int) -> int:
        x = p_le(b, v)
        if x == 0:
            return -999999999
        if x == -999999999:
            return 0
        return -x

    def add_cl(lits: List[int]) -> None:
        out = []
        for x in lits:
            if x == -999999999:
                return
            if x == 0:
                continue
            out.append(x)
        cnf.add(*out)

    # 1. Source-stack LIFO order (unconditional even for k >= 1!)
    for b_up, b_low in bad_above_bad:
        for p in range(1, min_below[b_low]):
            add_cl([p_gt(b_low, p), p_le(b_up, p)])

    # 2. First destination stack dest[(b, s)] for ALL s != init_stack[b] (never pre-prune to empty clause!)
    dest: Dict[Tuple[int, int], int] = {}
    by_dest: List[List[int]] = [[] for _ in range(S)]
    for b in bad_blocks:
        s0 = init_stack[b]
        cands = [s for s in range(S) if s != s0]
        for s in cands:
            v = cnf.new_var()
            dest[(b, s)] = v
            by_dest[s].append(b)
            # Good_0 non-blocking: (~ex(b) & ~ex(g) & dest(b,s)) => p(b) > g
            for g in good_in_stack[s]:
                if g < b:
                    add_cl([ex[b], ex[g], -v, p_gt(b, g)])
        cnf.exactly_one([dest[(b, s)] for s in cands])

    # 3. Initial Bad_0(s) non-blocking (only needs ~ex(b), NOT ~ex(bp)!)
    for b in bad_blocks:
        mb = min_below[b]
        s0 = init_stack[b]
        for s in range(S):
            if s == s0:
                continue
            dv = dest[(b, s)]
            for bp in bad_in_stack[s]:
                if bp < b:
                    for p in range(1, mb):
                        add_cl([ex[b], -dv, p_gt(b, p), p_le(bp, p)])
                    add_cl([ex[b], -dv, p_le(bp, mb)])
                else:
                    for p in range(1, min(mb, b + 1)):
                        add_cl([ex[b], -dv, p_gt(bp, b), p_gt(b, p), p_le(bp, p)])
                    add_cl([ex[b], -dv, p_gt(bp, b), p_le(bp, mb)])

    # 4. Pairwise non-exempt relocated blocks b1 < b2 landing on same stack s (O(S*B*N) prefix-OR)
    for s in range(S):
        arr = sorted(by_dest[s])
        if len(arr) < 2:
            continue
        max_p = max(min_below[b] for b in arr) - 1
        for p in range(1, max_p + 1):
            active = [b for b in arr if b > p and (p_le(b, p) != 0 or min_below[b] >= p + 1)]
            if len(active) < 2:
                continue
            prev_has: Optional[int] = None
            for idx, b in enumerate(active):
                dv = dest[(b, s)]
                if prev_has is not None and min_below[b] >= p + 1:
                    # ~(prev_has & ~ex(b) & dv & p(b) > p & p(b) <= p+1)
                    add_cl([-prev_has, ex[b], -dv, p_le(b, p), p_gt(b, p + 1)])
                if idx + 1 < len(active):
                    pl = p_le(b, p)
                    if pl != 0:
                        nh = cnf.new_var()
                        if prev_has is not None:
                            cnf.add(-prev_has, nh)
                        # (~ex(b) & dv & p(b) <= p) => nh
                        add_cl([ex[b], -dv, p_gt(b, p), nh])
                        prev_has = nh

    # 5. Phase-boundary height constraints (100% sound for UNSAT)
    if max_h < N:
        if height_stride <= 1:
            check_phases = list(range(1, N))
        else:
            check_phases = sorted(set(range(1, min(N, dense_prefix + 1))) | set(range(1, N, height_stride)))
        for s in range(S):
            for p in check_phases:
                dyn_lits: List[int] = []
                # Good_0(s) with g > p and ~ex(g)
                for g in good_in_stack[s]:
                    if g > p:
                        dyn_lits.append(-ex[g])
                # Initial Bad_0(s) with p(bp) > p (unconditional on ex(bp))
                fixed_cnt = 0
                for bp in bad_in_stack[s]:
                    lit = p_gt(bp, p)
                    if lit == -999999999:
                        fixed_cnt += 1
                    elif lit != 0:
                        dyn_lits.append(lit)
                # Relocated b with ~ex(b) & dest(b,s) & p(b) <= p & b > p
                for b in by_dest[s]:
                    if b <= p:
                        continue
                    pl = p_le(b, p)
                    if pl == 0:
                        continue
                    dv = dest[(b, s)]
                    aux = cnf.new_var()
                    add_cl([ex[b], -dv, p_gt(b, p), aux])
                    dyn_lits.append(aux)
                rem = max_h - fixed_cnt
                if rem < 0:
                    cnf.add()
                elif rem < len(dyn_lits):
                    cnf.at_most_k(dyn_lits, rem)

    # 6. Exact slack cardinality: sum_{x=1..N} ex(x) <= k
    cnf.at_most_k([ex[x] for x in range(1, N + 1)], k)

    return cnf, {"S": S, "N": N, "max_h": max_h, "k": k, "lb1": len(bad_blocks)}


def run_cadical_strict_nonempty_lrat(cnf_path: Path, lrat_path: Path, timeout_sec: int = 60) -> Tuple[str, float, int, str]:
    t0 = time.monotonic()
    proc = subprocess.run(
        [str(CADICAL), "--lrat", "--no-binary", str(cnf_path), str(lrat_path)],
        capture_output=True,
        text=True,
        timeout=timeout_sec,
    )
    sec = time.monotonic() - t0
    if proc.returncode == 10:
        return "SAT", sec, 0, "SAT"
    if proc.returncode == 20:
        sz = lrat_path.stat().st_size if lrat_path.exists() else 0
        chk = subprocess.run(
            [str(LRAT_VERIFY), str(cnf_path), str(lrat_path)],
            capture_output=True,
            text=True,
            timeout=timeout_sec,
        )
        if chk.returncode != 0:
            raise RuntimeError(f"lrat_verify FAILED: {chk.stderr.strip()}")
        return "UNSAT", sec, sz, chk.stdout.strip()
    raise RuntimeError(f"CaDiCaL rc={proc.returncode}")


def main() -> int:
    rng = random.Random(20261206)
    configs = [
        (3, 6, 3), (3, 7, 3), (3, 7, 4), (3, 8, 4),
        (4, 7, 3), (4, 8, 3), (4, 9, 3), (4, 8, 4),
    ]
    n_bays = 200
    total_tested = 0
    false_unsat = 0
    sound_sat_at_opt = 0

    k0_refute_elig = 0
    k0_refuted_nonempty = 0
    k1_refute_elig = 0
    k1_refuted_nonempty = 0
    k2_refute_elig = 0
    k2_refuted_nonempty = 0
    k1_examples = []
    mutant_check_done = None

    with tempfile.TemporaryDirectory(prefix="bk_rung1b_") as td:
        td_p = Path(td)
        for bi in range(n_bays):
            S, N, max_h = configs[bi % len(configs)]
            # Sample random valid bay with height <= max_h
            while True:
                perm = list(range(1, N + 1))
                rng.shuffle(perm)
                stacks = [[] for _ in range(S)]
                ok = True
                for b in perm:
                    cands = [s for s in range(S) if len(stacks[s]) < max_h]
                    if not cands:
                        ok = False
                        break
                    stacks[rng.choice(cands)].append(b)
                if ok and ub.compute_lb1(stacks) > 0:
                    break

            lb1 = ub.compute_lb1(stacks)
            opt_true, _ = ub.bfs_exact_ubrp(stacks, max_h)
            k_opt = opt_true - lb1
            total_tested += 1

            # Soundness check: MUST be SAT at k = k_opt (budget = opt_true)
            cnf_sat, _ = encode_bk_phase_cnf(stacks, max_h, k_opt)
            p_sat = td_p / f"b{bi}_sat.cnf"
            l_sat = td_p / f"b{bi}_sat.lrat"
            cnf_sat.write_dimacs(p_sat)
            st_sat, _, _, _ = run_cadical_strict_nonempty_lrat(p_sat, l_sat)
            if st_sat != "SAT":
                false_unsat += 1
                raise RuntimeError(f"SOUNDNESS FAILURE: false UNSAT on bay {bi} (S={S},N={N},H={max_h},LB1={lb1},opt={opt_true},k={k_opt})")
            sound_sat_at_opt += 1

            # Refutation power check at k_ref = k_opt - 1 (budget = opt_true - 1) whenever k_opt >= 1
            if k_opt >= 1:
                k_ref = k_opt - 1
                cnf_ref, _ = encode_bk_phase_cnf(stacks, max_h, k_ref)
                p_ref = td_p / f"b{bi}_ref.cnf"
                l_ref = td_p / f"b{bi}_ref.lrat"
                cnf_ref.write_dimacs(p_ref)
                st_ref, sec_ref, sz_ref, msg_ref = run_cadical_strict_nonempty_lrat(p_ref, l_ref)

                nonempty_ok = (st_ref == "UNSAT" and sz_ref > 0 and "steps=" in msg_ref)
                if k_ref == 0:
                    k0_refute_elig += 1
                    if nonempty_ok:
                        k0_refuted_nonempty += 1
                elif k_ref == 1:
                    k1_refute_elig += 1
                    if nonempty_ok:
                        k1_refuted_nonempty += 1
                        if len(k1_examples) < 5:
                            k1_examples.append({
                                "bay_idx": bi, "S": S, "N": N, "max_h": max_h,
                                "lb1": lb1, "opt_true": opt_true, "k_refuted": k_ref,
                                "cnf_vars": cnf_ref.nvars, "cnf_clauses": len(cnf_ref.clauses),
                                "lrat_bytes": sz_ref, "lrat_msg": msg_ref,
                                "solve_sec": round(sec_ref, 4),
                            })
                        if mutant_check_done is None:
                            # Test 3 invalid proof mutants directly on this real k=1 U-BRP LRAT proof!
                            lines = l_ref.read_text(encoding="utf-8").splitlines()
                            m_trunc = td_p / "k1_m_trunc.lrat"
                            m_trunc.write_text("\n".join(lines[:-1]) + "\n", encoding="utf-8")
                            r_trunc = subprocess.run([str(LRAT_VERIFY), str(p_ref), str(m_trunc)], capture_output=True).returncode != 0
                            last_t = lines[-1].split()
                            m_drop = td_p / "k1_m_drop.lrat"
                            bad_l = " ".join(last_t[:2] + last_t[3:]) if len(last_t) > 4 else f"{last_t[0]} 0 0"
                            m_drop.write_text("\n".join(lines[:-1] + [bad_l]) + "\n", encoding="utf-8")
                            r_drop = subprocess.run([str(LRAT_VERIFY), str(p_ref), str(m_drop)], capture_output=True).returncode != 0
                            m_bogus = td_p / "k1_m_bogus.lrat"
                            m_bogus.write_text("\n".join(lines[:-1] + [f"{last_t[0]} 0 999999 0"]) + "\n", encoding="utf-8")
                            r_bogus = subprocess.run([str(LRAT_VERIFY), str(p_ref), str(m_bogus)], capture_output=True).returncode != 0
                            mutant_check_done = {
                                "source_bay": bi, "k_refuted": k_ref, "lrat_bytes": sz_ref,
                                "truncated_rejected": r_trunc, "dropped_hint_rejected": r_drop,
                                "bogus_id_rejected": r_bogus,
                            }
                else:
                    k2_refute_elig += 1
                    if nonempty_ok:
                        k2_refuted_nonempty += 1

    # Also test R041608_0380_004 with k=0 under this new non-empty-clause B+k encoder!
    ll4_res = None
    dat4 = BOLD / "ll64/R041608_0380_004.dat"
    if dat4.exists():
        import verify_ubrp
        S4, N4, st4 = verify_ubrp.load_caserta_instance(dat4)
        cnf4, _ = encode_bk_phase_cnf(st4, max_h=8, k=0, height_stride=8, dense_prefix=24)
        with tempfile.TemporaryDirectory(prefix="ll4_nonempty_") as td2:
            p4 = Path(td2) / "ll4.cnf"
            l4 = Path(td2) / "ll4.lrat"
            cnf4.write_dimacs(p4)
            st_4, sec_4, sz_4, msg_4 = run_cadical_strict_nonempty_lrat(p4, l4, timeout_sec=120)
            ll4_res = {
                "instance": "R041608_0380_004", "k": 0, "status": st_4,
                "solve_sec": round(sec_4, 3), "lrat_bytes": sz_4, "lrat_msg": msg_4,
                "lrat_sha256": hashlib.sha256(l4.read_bytes()).hexdigest() if l4.exists() else None,
            }

    report = {
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "host": "MacBook (Joan Gemini Lead, non-timing calibration)",
        "rung1b_tiny_bays": {
            "total_random_bays": total_tested,
            "sound_sat_at_opt_true": sound_sat_at_opt,
            "false_unsats": false_unsat,
            "k0_refute_eligible": k0_refute_elig,
            "k0_refuted_nonempty_lrat": k0_refuted_nonempty,
            "k1_refute_eligible": k1_refute_elig,
            "k1_refuted_nonempty_lrat": k1_refuted_nonempty,
            "k2plus_refute_eligible": k2_refute_elig,
            "k2plus_refuted_nonempty_lrat": k2_refuted_nonempty,
            "k1_nonempty_lrat_examples": k1_examples,
            "k1_real_proof_mutant_checks": mutant_check_done,
        },
        "rung2b_ll64_0380_004_nonempty_lrat": ll4_res,
    }
    out_p = BOLD / "bold_rung1b_bk_phase_report_2026-12-06.json"
    out_p.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"WROTE {out_p} sha256={hashlib.sha256(out_p.read_bytes()).hexdigest()}")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
