#!/usr/bin/env python3
"""
Bold Experiment — Dispatch (#1858):
v5 Complete Source-Stack LIFO + Acyclic Intra-Phase Stack-Departure DAG B+k SAT Relaxation
(ubrp_bk_v5_rungs.py).

Strictly PROVISIONAL pending independent Astra clean-room replay and upstream literature check.

Upgrades audited ubrp_bk_v4_rungs.py (sha256: 789a60293c91256ccc76be434c80d6ef0ce28b81fc65a844fca96357be684378,
Fable 5.2 #1857: 0 violations across 2,777 tiny bays / 59,561 legal plans + 40/40 real 6-10 H+2 solutions)
by integrating ONLY the two missing zero-dominance source-stack LIFO clauses identified in #1854/#1857:
  1. good_above_bad (Fable #1857 add_gab): for Good_0 g_up sitting above Bad_0 b_low on s_0
     (note g_up < min_below[b_low] always):
       - k <= 0 or g_up == 1: p1(b_low) > g_up
       - k >= 1 and g_up >= 2: (p1(b_low) <= g_up => ex1(g_up)) AND
         for p in 1..g_up-2: (p1(b_low) <= p => p1(g_up) <= p).
  2. above_good_good boundary p == g_up (#1854): since g_up is retrieved at the END of phase g_up,
     (ex1(g_low) & p1(g_low) <= g_up) => ex1(g_up).
  3. Dual independent LRAT verification on every Caserta 6-10 / LL-64 UNSAT proof and mutant test:
     both standalone C lrat_verify AND upstream marijnheule/drat-trim lrat-check (commit 2e3b2dc0).
"""

from __future__ import annotations

import gzip
import hashlib
import json
import multiprocessing as mp
import random
import subprocess
import sys
import tarfile
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Optional, Tuple

BASE = Path("/Users/projectfrits/math-lab-gemini/work/autostore-ubrp")
BOLD = BASE / "bold_sat_bk"
DATA_DIR = BASE / "data/BRP/unpacked/data"
CERTS_DIR = BASE / "macbook_results/certs"
SOLS_6_10_TAR = BASE / "studio_h2_replay/sols_6_10_h2.tar.gz"
CADICAL = BOLD / "tools/cadical/build/cadical"
LRAT_VERIFY = BOLD / "lrat_verify"
LRAT_CHECK = BOLD / "tools/drat-trim/lrat-check"
VERIFY_UBRP = BASE / "scripts/verify_ubrp.py"

sys.path.insert(0, str(BOLD))
import ubrp_bold_rungs as ub  # noqa: E402
import ubrp_bk_phase_rungs as prev_bk  # noqa: E402


def encode_bk_v5_cnf(
    stacks: List[List[int]],
    max_h: int,
    k: int,
    height_stride: int = 1,
    dense_prefix: int = 40,
    dag_max_phase: Optional[int] = None,
    return_varmap: bool = False,
) -> Tuple[ub.CNFBuilder, dict]:
    S = len(stacks)
    N = sum(len(st) for st in stacks)
    cnf = ub.CNFBuilder()

    bad_blocks: List[int] = []
    good_blocks: List[int] = []
    is_bad: Dict[int, bool] = {}
    good_in_stack: List[List[int]] = [[] for _ in range(S)]
    bad_in_stack: List[List[int]] = [[] for _ in range(S)]
    init_stack: Dict[int, int] = {}
    min_below: Dict[int, int] = {}
    bad_above_bad: List[Tuple[int, int]] = []
    above_good_bad: List[Tuple[int, int]] = []   # (b_up in Bad_0, g_low in Good_0)
    above_good_good: List[Tuple[int, int]] = []  # (g_up in Good_0, g_low in Good_0)
    good_above_bad: List[Tuple[int, int]] = []   # (g_up in Good_0, b_low in Bad_0) — NEW in v5!

    for s, st in enumerate(stacks):
        if not st:
            continue
        running_min = st[0]
        seen_bad_below: List[int] = []
        seen_good_below: List[int] = []
        for idx, b in enumerate(st):
            init_stack[b] = s
            if idx == 0 or b < running_min:
                running_min = b
                good_blocks.append(b)
                good_in_stack[s].append(b)
                is_bad[b] = False
                for g_low in seen_good_below:
                    above_good_good.append((b, g_low))
                for b_low in seen_bad_below:
                    good_above_bad.append((b, b_low))
                seen_good_below.append(b)
            else:
                bad_blocks.append(b)
                bad_in_stack[s].append(b)
                is_bad[b] = True
                min_below[b] = running_min
                for b_low in seen_bad_below:
                    bad_above_bad.append((b, b_low))
                for g_low in seen_good_below:
                    above_good_bad.append((b, g_low))
                seen_bad_below.append(b)

    TRUE = -999999999
    FALSE = 0

    def add_cl(lits: List[int]) -> None:
        out: List[int] = []
        for x in lits:
            if x == TRUE:
                return
            if x == FALSE:
                continue
            out.append(x)
        cnf.add(*out)

    # 1. Weighted slack indicators ex1[x], ex2[x]
    ex1: Dict[int, int] = {}
    ex2: Dict[int, int] = {}
    for x in range(1, N + 1):
        if k <= 0 or x == 1:
            ex1[x] = FALSE
            ex2[x] = FALSE
        elif k == 1:
            ex1[x] = cnf.new_var()
            ex2[x] = FALSE
        else:
            ex1[x] = cnf.new_var()
            ex2[x] = cnf.new_var()
            add_cl([-ex2[x], ex1[x]])

    def neg(lit: int) -> int:
        if lit == TRUE:
            return FALSE
        if lit == FALSE:
            return TRUE
        return -lit

    # 2. Move 1 phases p1(b) for b in Bad_0: domain 1..min_below[b]
    p1_le_var: Dict[Tuple[int, int], int] = {}
    for b in bad_blocks:
        mb = min_below[b]
        for p in range(1, mb):
            p1_le_var[(b, p)] = cnf.new_var()
        for p in range(1, mb - 1):
            cnf.add(-p1_le_var[(b, p)], p1_le_var[(b, p + 1)])

    # Move 1 phases p1(g) for g in Good_0 (when k >= 1 and g >= 2): domain 1..g-1
    if k >= 1:
        for g in good_blocks:
            if g <= 1:
                continue
            for p in range(1, g - 1):
                p1_le_var[(g, p)] = cnf.new_var()
            for p in range(1, g - 2):
                cnf.add(-p1_le_var[(g, p)], p1_le_var[(g, p + 1)])

    def p1_le(x: int, v: int) -> int:
        ub_p = min_below[x] if is_bad[x] else (x - 1)
        if v <= 0:
            return FALSE
        if v >= ub_p:
            return TRUE
        return p1_le_var[(x, v)]

    def p1_gt(x: int, v: int) -> int:
        return neg(p1_le(x, v))

    # Move 2 phases p2(b) for b in Bad_0 (when k >= 1): domain 1..b-1
    p2_le_var: Dict[Tuple[int, int], int] = {}
    if k >= 1:
        for b in bad_blocks:
            for p in range(1, b - 1):
                p2_le_var[(b, p)] = cnf.new_var()
            for p in range(1, b - 2):
                cnf.add(-p2_le_var[(b, p)], p2_le_var[(b, p + 1)])

    def p2_le(b: int, v: int) -> int:
        if v <= 0:
            return FALSE
        if v >= b - 1:
            return TRUE
        return p2_le_var[(b, v)]

    def p2_gt(b: int, v: int) -> int:
        return neg(p2_le(b, v))

    # 3. Complete 4-case Source-Stack LIFO ordering (100% zero-dominance, unconditional on ex2!)
    # Case 3a: Bad_0 above Bad_0
    for b_up, b_low in bad_above_bad:
        for p in range(1, min_below[b_low]):
            add_cl([p1_gt(b_low, p), p1_le(b_up, p)])

    # Case 3b (NEW in v5, Fable #1857 add_gab): Good_0 g_up above Bad_0 b_low on s_0
    # Note g_up < min_below[b_low] ALWAYS because g_up reduced running_min above b_low.
    for g_up, b_low in good_above_bad:
        assert g_up < min_below[b_low]
        if k <= 0 or g_up == 1:
            add_cl([p1_gt(b_low, g_up)])
        else:
            # p1(b_low) <= g_up => ex1(g_up)
            add_cl([p1_gt(b_low, g_up), ex1[g_up]])
            # for p <= g_up - 2: p1(b_low) <= p => p1(g_up) <= p
            for p in range(1, g_up - 1):
                add_cl([p1_gt(b_low, p), p1_le(g_up, p)])

    if k >= 1:
        # Case 3c: Bad_0 above Good_0
        for b_up, g_low in above_good_bad:
            if g_low <= 1:
                continue
            for p in range(1, min(min_below[b_up], g_low)):
                add_cl([neg(ex1[g_low]), p1_gt(g_low, p), p1_le(b_up, p)])
        # Case 3d: Good_0 above Good_0 (v5 adds p == g_up boundary before g_up retrieval!)
        for g_up, g_low in above_good_good:
            if g_low <= 1:
                continue
            for p in range(1, g_up):
                add_cl([neg(ex1[g_low]), p1_gt(g_low, p), ex1[g_up]])
                if g_up >= 2:
                    add_cl([neg(ex1[g_low]), p1_gt(g_low, p), p1_le(g_up, p)])
            # Boundary p == g_up: g_up is not retrieved until END of phase g_up
            add_cl([neg(ex1[g_low]), p1_gt(g_low, g_up), ex1[g_up]])
        # Bad_0 Move 1 <= Move 2
        for b in bad_blocks:
            for p in range(1, min_below[b]):
                add_cl([neg(ex1[b]), p2_gt(b, p), p1_le(b, p)])

    # 4. Destination variables d1 and d2
    d1: Dict[Tuple[int, int], int] = {}
    d2: Dict[Tuple[int, int], int] = {}
    for b in bad_blocks:
        s0 = init_stack[b]
        cands = [s for s in range(S) if s != s0]
        for s in cands:
            d1[(b, s)] = cnf.new_var()
        cnf.exactly_one([d1[(b, s)] for s in cands])
        if k >= 1:
            for s in range(S):
                d2[(b, s)] = cnf.new_var()
            cnf.exactly_one([d2[(b, s)] for s in range(S)])
            for s in cands:
                add_cl([neg(ex1[b]), ex2[b], -d1[(b, s)], -d2[(b, s)]])

    if k >= 1:
        for g in good_blocks:
            if g <= 1:
                continue
            s0 = init_stack[g]
            cands = [s for s in range(S) if s != s0]
            for s in cands:
                d1[(g, s)] = cnf.new_var()
            cnf.exactly_one([d1[(g, s)] for s in cands])

    # 5. Non-blocking at Move 1 of b in Bad_0 (d1(b) = s)
    for b in bad_blocks:
        mb = min_below[b]
        s0 = init_stack[b]
        for s in range(S):
            if s == s0:
                continue
            dv = d1[(b, s)]
            for g in good_in_stack[s]:
                if g < b:
                    add_cl([ex1[b], ex1[g], -dv, p1_gt(b, g)])
                    if k >= 1:
                        add_cl([ex1[g], -dv, p1_gt(b, g), p2_le(b, g)])
                        if g >= 2:
                            for p in range(1, min(mb, g - 1)):
                                add_cl([neg(ex1[g]), ex1[b], -dv, p1_gt(b, p), p1_le(g, p)])
                                add_cl([neg(ex1[g]), -dv, p1_gt(b, p), p1_le(g, p), p2_le(b, g - 1)])
                            if mb <= g - 2:
                                add_cl([neg(ex1[g]), ex1[b], -dv, p1_le(g, mb)])
                                add_cl([neg(ex1[g]), -dv, p1_le(g, mb), p2_le(b, g - 1)])
                elif k >= 1 and g > b and b >= 2:
                    for p in range(1, min(mb, b - 1)):
                        add_cl([neg(ex1[g]), ex1[b], -dv, p1_gt(g, b - 1), p1_gt(b, p), p1_le(g, p)])
                    if mb <= b - 2:
                        add_cl([neg(ex1[g]), ex1[b], -dv, p1_gt(g, b - 1), p1_le(g, mb)])
            for bp in bad_in_stack[s]:
                if bp < b:
                    for p in range(1, mb):
                        add_cl([ex1[b], -dv, p1_gt(b, p), p1_le(bp, p)])
                        if k >= 1:
                            add_cl([-dv, p1_gt(b, p), p1_le(bp, p), p2_le(b, min_below[bp])])
                    add_cl([ex1[b], -dv, p1_le(bp, mb)])
                    if k >= 1:
                        add_cl([-dv, p1_le(bp, mb), p2_le(b, min_below[bp])])
                else:
                    for p in range(1, min(mb, b + 1)):
                        add_cl([ex1[b], -dv, p1_gt(bp, b), p1_gt(b, p), p1_le(bp, p)])
                    add_cl([ex1[b], -dv, p1_gt(bp, b), p1_le(bp, mb)])

    # 6. Same-Stack LIFO-Inversion Exclusion (guarded by p1_gt(b2, b1))
    for b1, b2 in bad_above_bad:
        if b1 < b2:
            s0 = init_stack[b1]
            for s in range(S):
                if s == s0:
                    continue
                add_cl([ex1[b1], ex1[b2], -d1[(b1, s)], -d1[(b2, s)], p1_gt(b2, b1)])
                if k >= 1:
                    add_cl([ex1[b1], -d1[(b1, s)], -d1[(b2, s)], p1_gt(b2, b1), p2_le(b2, b1)])

    if k >= 1:
        for b_up, g_low in above_good_bad:
            if b_up < g_low and g_low >= 2:
                s0 = init_stack[b_up]
                for s in range(S):
                    if s == s0:
                        continue
                    add_cl([ex1[b_up], neg(ex1[g_low]), ex2[g_low], -d1[(b_up, s)], -d1[(g_low, s)], p1_gt(g_low, b_up)])
        for g_up, g_low in above_good_good:
            if g_up >= 2:
                s0 = init_stack[g_up]
                for s in range(S):
                    if s == s0:
                        continue
                    add_cl([neg(ex1[g_up]), ex2[g_up], neg(ex1[g_low]), ex2[g_low], -d1[(g_up, s)], -d1[(g_low, s)], p1_gt(g_low, g_up - 1)])

    # 7. Non-blocking at Move 2 of b in Bad_0
    if k >= 1:
        for b in bad_blocks:
            for s in range(S):
                dv2 = d2[(b, s)]
                for g in good_in_stack[s]:
                    if g < b:
                        add_cl([neg(ex1[b]), ex2[b], ex1[g], -dv2, p2_gt(b, g)])
                        if g >= 2:
                            for p in range(1, min(g - 1, b - 1)):
                                add_cl([neg(ex1[b]), ex2[b], neg(ex1[g]), -dv2, p2_gt(b, p), p1_le(g, p)])
                    elif g > b and b >= 2:
                        for p in range(1, b - 1):
                            add_cl([neg(ex1[b]), ex2[b], neg(ex1[g]), -dv2, p1_gt(g, b - 1), p2_gt(b, p), p1_le(g, p)])
                for bp in bad_in_stack[s]:
                    if bp == b:
                        continue
                    if bp < b:
                        for p in range(1, min(min_below[bp], b - 1)):
                            add_cl([neg(ex1[b]), ex2[b], -dv2, p2_gt(b, p), p1_le(bp, p)])
                    else:
                        for p in range(1, min(b, b - 1)):
                            add_cl([neg(ex1[b]), ex2[b], -dv2, p1_gt(bp, b), p2_gt(b, p), p1_le(bp, p)])

        # 8. Non-blocking at Move 1 of g in Good_0
        for g in good_blocks:
            if g <= 1:
                continue
            s0 = init_stack[g]
            for s in range(S):
                if s == s0:
                    continue
                dv = d1[(g, s)]
                for g2 in good_in_stack[s]:
                    if g2 < g:
                        add_cl([neg(ex1[g]), ex2[g], ex1[g2], -dv, p1_gt(g, g2)])
                        if g2 >= 2:
                            for p in range(1, min(g2 - 1, g - 1)):
                                add_cl([neg(ex1[g]), ex2[g], neg(ex1[g2]), -dv, p1_gt(g, p), p1_le(g2, p)])
                    elif g2 > g and g >= 2:
                        for p in range(1, g - 1):
                            add_cl([neg(ex1[g]), ex2[g], neg(ex1[g2]), -dv, p1_gt(g2, g - 1), p1_gt(g, p), p1_le(g2, p)])
                for bp in bad_in_stack[s]:
                    if bp < g:
                        for p in range(1, min(min_below[bp], g - 1)):
                            add_cl([neg(ex1[g]), ex2[g], -dv, p1_gt(g, p), p1_le(bp, p)])
                    else:
                        for p in range(1, g - 1):
                            add_cl([neg(ex1[g]), ex2[g], -dv, p1_gt(bp, g), p1_gt(g, p), p1_le(bp, p)])

    # 9. Pairwise Final-Destination Non-Blocking via O(S*N^2) prefix-OR
    for s in range(S):
        cands_s: List[int] = []
        for x in range(1, N + 1):
            if is_bad[x]:
                if init_stack[x] != s or k >= 1:
                    cands_s.append(x)
            elif k >= 1 and x >= 2 and init_stack[x] != s:
                cands_s.append(x)
        if len(cands_s) < 2:
            continue
        max_p = N - 2
        if k == 0:
            max_p = max(min_below[b] for b in cands_s) - 1
        for p in range(1, max_p + 1):
            active = [x for x in cands_s if x > p]
            last_p1_idx = -1
            for idx, x in enumerate(active):
                can_p1 = False
                if is_bad[x]:
                    if init_stack[x] != s and min_below[x] >= p + 1:
                        can_p1 = True
                    elif k >= 1 and x - 1 >= p + 1:
                        can_p1 = True
                elif k >= 1 and x - 1 >= p + 1:
                    can_p1 = True
                if can_p1:
                    last_p1_idx = idx
            if last_p1_idx < 1:
                continue
            active = active[: last_p1_idx + 1]
            prev_has: Optional[int] = None
            for idx, x in enumerate(active):
                if prev_has is not None:
                    if is_bad[x]:
                        if init_stack[x] != s and min_below[x] >= p + 1:
                            add_cl([-prev_has, ex1[x], -d1[(x, s)], p1_le(x, p), p1_gt(x, p + 1)])
                        if k >= 1 and x - 1 >= p + 1:
                            add_cl([-prev_has, neg(ex1[x]), ex2[x], -d2[(x, s)], p2_le(x, p), p2_gt(x, p + 1)])
                    else:
                        if x - 1 >= p + 1:
                            add_cl([-prev_has, neg(ex1[x]), ex2[x], -d1[(x, s)], p1_le(x, p), p1_gt(x, p + 1)])
                if idx + 1 < len(active):
                    can_m1 = (is_bad[x] and init_stack[x] != s and p1_le(x, p) != FALSE)
                    can_m2 = (is_bad[x] and k >= 1 and p2_le(x, p) != FALSE)
                    can_g1 = ((not is_bad[x]) and k >= 1 and x >= 2 and p1_le(x, p) != FALSE)
                    if can_m1 or can_m2 or can_g1:
                        nh = cnf.new_var()
                        if prev_has is not None:
                            cnf.add(-prev_has, nh)
                        if can_m1:
                            add_cl([ex1[x], -d1[(x, s)], p1_gt(x, p), nh])
                        if can_m2:
                            add_cl([neg(ex1[x]), ex2[x], -d2[(x, s)], p2_gt(x, p), nh])
                        if can_g1:
                            add_cl([neg(ex1[x]), ex2[x], -d1[(x, s)], p1_gt(x, p), nh])
                        prev_has = nh

    # 10. Exact Phase-Boundary Conservation & Pre-Retrieval Height Cap (includes block p)
    if max_h < N:
        if height_stride <= 1:
            check_phases = list(range(1, N))
        else:
            check_phases = sorted(set(range(1, min(N, dense_prefix + 1))) | set(range(1, N, height_stride)))
        for s in range(S):
            for p in check_phases:
                dyn_lits: List[int] = []
                fixed_cnt = 0

                if not is_bad[p]:
                    if init_stack[p] == s:
                        if k == 0 or p == 1:
                            fixed_cnt += 1
                        else:
                            dyn_lits.append(neg(ex1[p]))
                    elif k >= 1 and p >= 2:
                        aux_p = cnf.new_var()
                        add_cl([neg(ex1[p]), ex2[p], -d1[(p, s)], aux_p])
                        dyn_lits.append(aux_p)
                else:
                    if k == 0:
                        if init_stack[p] != s:
                            dyn_lits.append(d1[(p, s)])
                    else:
                        aux_p = cnf.new_var()
                        if init_stack[p] != s:
                            add_cl([ex1[p], -d1[(p, s)], aux_p])
                        add_cl([neg(ex1[p]), ex2[p], -d2[(p, s)], aux_p])
                        dyn_lits.append(aux_p)

                for g in good_in_stack[s]:
                    if g <= p:
                        continue
                    if k == 0:
                        fixed_cnt += 1
                    else:
                        if p1_gt(g, p) == FALSE:
                            dyn_lits.append(neg(ex1[g]))
                        else:
                            aux = cnf.new_var()
                            add_cl([ex1[g], aux])
                            add_cl([p1_le(g, p), aux])
                            dyn_lits.append(aux)

                for bp in bad_in_stack[s]:
                    if bp <= p:
                        continue
                    lit = p1_gt(bp, p)
                    if lit == TRUE:
                        fixed_cnt += 1
                    elif lit != FALSE:
                        dyn_lits.append(lit)

                for b in bad_blocks:
                    if b <= p or init_stack[b] == s:
                        continue
                    if p1_le(b, p) == FALSE:
                        continue
                    dv = d1[(b, s)]
                    aux = cnf.new_var()
                    add_cl([ex1[b], -dv, p1_gt(b, p), aux])
                    if k >= 1 and p2_gt(b, p) != FALSE:
                        add_cl([neg(ex1[b]), -dv, p1_gt(b, p), p2_le(b, p), aux])
                    dyn_lits.append(aux)

                if k >= 1:
                    for b in bad_blocks:
                        if b <= p or p2_le(b, p) == FALSE:
                            continue
                        aux = cnf.new_var()
                        add_cl([neg(ex1[b]), ex2[b], -d2[(b, s)], p2_gt(b, p), aux])
                        dyn_lits.append(aux)

                    for g in good_blocks:
                        if g <= p or g <= 1 or init_stack[g] == s:
                            continue
                        if p1_le(g, p) == FALSE:
                            continue
                        aux = cnf.new_var()
                        add_cl([neg(ex1[g]), ex2[g], -d1[(g, s)], p1_gt(g, p), aux])
                        dyn_lits.append(aux)

                rem = max_h - fixed_cnt
                if rem < 0:
                    v_imp = cnf.new_var()
                    cnf.add(v_imp)
                    cnf.add(-v_imp)
                elif rem < len(dyn_lits):
                    cnf.at_most_k(dyn_lits, rem)

    # 11. Acyclic Intra-Phase Stack-Departure DAG (100% sound, zero dominance!)
    if S >= 2 and bad_blocks:
        if k == 0:
            max_dag_p = max(min_below[b] for b in bad_blocks)
        else:
            max_dag_p = N - 1
        if dag_max_phase is not None:
            max_dag_p = min(max_dag_p, dag_max_phase)

        for p in range(1, max_dag_p + 1):
            dep_stacks: List[int] = []
            for s in range(S):
                can_s = any(min_below[b] >= p for b in bad_in_stack[s])
                if not can_s and k >= 1:
                    if any(g - 1 >= p for g in good_in_stack[s]):
                        can_s = True
                    elif p >= 2 and any(init_stack[b] != s and b - 1 >= p and p1_le(b, p - 1) != FALSE for b in bad_blocks):
                        can_s = True
                if can_s:
                    dep_stacks.append(s)
            if len(dep_stacks) < 2:
                continue

            has_dep: Dict[int, int] = {s: cnf.new_var() for s in dep_stacks}
            stay_edge: Dict[Tuple[int, int], int] = {}
            for s1 in dep_stacks:
                for s2 in dep_stacks:
                    if s1 != s2:
                        stay_edge[(s1, s2)] = cnf.new_var()

            for s1 in dep_stacks:
                for b in bad_in_stack[s1]:
                    if min_below[b] < p:
                        continue
                    pl_prev = p1_le(b, p - 1)
                    pg_cur = p1_gt(b, p)
                    add_cl([pl_prev, pg_cur, has_dep[s1]])
                    for s2 in dep_stacks:
                        if s2 == s1:
                            continue
                        se = stay_edge[(s1, s2)]
                        add_cl([ex1[b], -d1[(b, s2)], pl_prev, pg_cur, se])
                        if k >= 1 and p2_gt(b, p) != FALSE:
                            add_cl([neg(ex1[b]), -d1[(b, s2)], pl_prev, pg_cur, p2_le(b, p), se])

                if k >= 1:
                    for g in good_in_stack[s1]:
                        if g - 1 < p:
                            continue
                        pl_prev = p1_le(g, p - 1)
                        pg_cur = p1_gt(g, p)
                        add_cl([neg(ex1[g]), pl_prev, pg_cur, has_dep[s1]])
                        for s2 in dep_stacks:
                            if s2 == s1:
                                continue
                            add_cl([neg(ex1[g]), ex2[g], -d1[(g, s2)], pl_prev, pg_cur, stay_edge[(s1, s2)]])

                    if p >= 2:
                        for b in bad_blocks:
                            if init_stack[b] == s1 or b - 1 < p or p1_le(b, p - 1) == FALSE:
                                continue
                            p1g_prev = p1_gt(b, p - 1)
                            p2l_prev = p2_le(b, p - 1)
                            p2g_cur = p2_gt(b, p)
                            add_cl([neg(ex1[b]), -d1[(b, s1)], p1g_prev, p2l_prev, p2g_cur, has_dep[s1]])
                            for s2 in dep_stacks:
                                if s2 == s1:
                                    continue
                                add_cl([
                                    neg(ex1[b]),
                                    ex2[b],
                                    -d1[(b, s1)],
                                    -d2[(b, s2)],
                                    p1g_prev,
                                    p2l_prev,
                                    p2g_cur,
                                    stay_edge[(s1, s2)],
                                ])

            for i in range(len(dep_stacks)):
                for j in range(i + 1, len(dep_stacks)):
                    s1, s2 = dep_stacks[i], dep_stacks[j]
                    cnf.add(-stay_edge[(s1, s2)], -stay_edge[(s2, s1)])

            M = len(dep_stacks)
            if M >= 3:
                r_le: Dict[Tuple[int, int], int] = {}
                for s in dep_stacks:
                    for v in range(M - 1):
                        r_le[(s, v)] = cnf.new_var()
                    for v in range(M - 2):
                        cnf.add(-r_le[(s, v)], r_le[(s, v + 1)])
                for s1 in dep_stacks:
                    for s2 in dep_stacks:
                        if s1 == s2:
                            continue
                        se = stay_edge[(s1, s2)]
                        hd2 = has_dep[s2]
                        cnf.add(-se, -hd2, -r_le[(s1, 0)])
                        cnf.add(-se, -hd2, r_le[(s2, M - 2)])
                        for v in range(M - 2):
                            cnf.add(-se, -hd2, -r_le[(s1, v + 1)], r_le[(s2, v)])

    # 12. Weighted slack cardinality: sum_{x=1..N} (ex1[x] + ex2[x]) <= k
    if k >= 1:
        slack_lits = [v for v in ex1.values() if v != FALSE] + [v for v in ex2.values() if v != FALSE]
        cnf.at_most_k(slack_lits, k)

    meta: dict = {"S": S, "N": N, "max_h": max_h, "k": k, "lb1": len(bad_blocks)}
    if return_varmap:
        meta.update(
            {
                "bad_blocks": bad_blocks,
                "good_blocks": good_blocks,
                "init_stack": init_stack,
                "min_below": min_below,
                "ex1": ex1,
                "ex2": ex2,
                "p1_le_var": p1_le_var,
                "p2_le_var": p2_le_var,
                "d1": d1,
                "d2": d2,
                "is_bad": is_bad,
            }
        )
    return cnf, meta


def load_caserta(path: Path) -> List[List[int]]:
    lines = [ln.strip() for ln in path.read_text().splitlines() if ln.strip()]
    S, _ = map(int, lines[0].split())
    stacks = []
    for ln in lines[1 : 1 + S]:
        parts = list(map(int, ln.split()))
        stacks.append(parts[1 : 1 + parts[0]])
    return stacks


def run_upstream_lrat_check(cnf_path: Path, lrat_path: Path, timeout_sec: int = 120) -> Tuple[bool, str]:
    proc = subprocess.run(
        [str(LRAT_CHECK), str(cnf_path), str(lrat_path)],
        capture_output=True,
        text=True,
        timeout=timeout_sec,
    )
    out_lines = [ln.strip() for ln in (proc.stdout + "\n" + proc.stderr).splitlines() if ln.strip()]
    ok = (proc.returncode == 0) and any(ln == "c VERIFIED" for ln in out_lines)
    summary = " | ".join([ln for ln in out_lines if ln.startswith("c VERIFIED") or ln.startswith("c NOT VERIFIED") or ln.startswith("c Added clauses")])
    return ok, summary or f"rc={proc.returncode}"


def run_cadical_dual_lrat(cnf_path: Path, lrat_path: Path, timeout_sec: int = 60, check_upstream: bool = True) -> dict:
    st, dt, sz, msg = prev_bk.run_cadical_strict_nonempty_lrat(cnf_path, lrat_path, timeout_sec=timeout_sec)
    rec = {
        "status": st,
        "solve_sec": round(dt, 3),
        "lrat_bytes": sz,
        "lrat_verify_msg": msg,
        "lrat_sha256": hashlib.sha256(lrat_path.read_bytes()).hexdigest() if (st == "UNSAT" and lrat_path.exists()) else "",
        "upstream_lrat_check_ok": None,
        "upstream_lrat_check_msg": "",
    }
    if st == "UNSAT" and check_upstream:
        ok_up, msg_up = run_upstream_lrat_check(cnf_path, lrat_path, timeout_sec=max(120, timeout_sec * 2))
        if not ok_up:
            raise RuntimeError(f"UPSTREAM drat-trim lrat-check FAILED on {cnf_path.name}: {msg_up}")
        rec["upstream_lrat_check_ok"] = ok_up
        rec["upstream_lrat_check_msg"] = msg_up
    return rec


def replay_incumbent_verify_ubrp(stacks: List[List[int]], max_h: int, moves: List[Tuple[int, int, int]]) -> bool:
    S = len(stacks)
    N = sum(len(st) for st in stacks)
    with tempfile.TemporaryDirectory(prefix="inc_rep_") as td:
        tdp = Path(td)
        dat_p = tdp / "bay.dat"
        sol_p = tdp / "bay.sol"
        dat_lines = [f"{S} {N}"]
        for st in stacks:
            dat_lines.append(f"{len(st)} " + " ".join(map(str, st)) if st else "0")
        dat_p.write_text("\n".join(dat_lines) + "\n", encoding="utf-8")

        cur = [list(st) for st in stacks]
        out_lines = [f"RELOCATIONS {len(moves)}"]
        next_ret = 1

        def drain_ret() -> None:
            nonlocal next_ret
            while next_ret <= N:
                found = False
                for si, st in enumerate(cur):
                    if st and st[-1] == next_ret:
                        st.pop()
                        out_lines.append(f"RET {next_ret} {si}")
                        next_ret += 1
                        found = True
                        break
                if not found:
                    break

        drain_ret()
        for b, u, v in moves:
            assert cur[u] and cur[u][-1] == b
            cur[u].pop()
            cur[v].append(b)
            out_lines.append(f"REL {b} {u} {v}")
            drain_ret()
        assert next_ret == N + 1
        sol_p.write_text("\n".join(out_lines) + "\n", encoding="utf-8")
        proc = subprocess.run(
            ["python3", str(VERIFY_UBRP), "--instance", str(dat_p), "--cert", str(sol_p), "--max-height", str(max_h)],
            capture_output=True,
            text=True,
            timeout=15,
        )
        return proc.returncode == 0


def bfs_exact_with_plan(stacks: List[List[int]], max_h: int) -> Tuple[int, List[Tuple[int, int, int]]]:
    from collections import deque

    N = sum(len(st) for st in stacks)
    S = len(stacks)
    start = tuple(tuple(st) for st in stacks)

    def drain(state, nxt):
        st = [list(col) for col in state]
        while nxt <= N:
            hit = False
            for col in st:
                if col and col[-1] == nxt:
                    col.pop()
                    nxt += 1
                    hit = True
                    break
            if not hit:
                break
        return tuple(tuple(col) for col in st), nxt

    init_s, init_n = drain(start, 1)
    if init_n > N:
        return 0, []
    q = deque([(init_s, init_n)])
    dist = {(init_s, init_n): 0}
    parent = {}
    while q:
        st, nxt = q.popleft()
        d = dist[(st, nxt)]
        for u in range(S):
            if not st[u]:
                continue
            b = st[u][-1]
            for v in range(S):
                if v == u or len(st[v]) >= max_h:
                    continue
                lst = [list(c) for c in st]
                lst[u].pop()
                lst[v].append(b)
                ns, nn = drain(tuple(tuple(c) for c in lst), nxt)
                if nn > N:
                    moves = [(b, u, v)]
                    cur_k = (st, nxt)
                    while cur_k in parent:
                        pk, mv = parent[cur_k]
                        moves.append(mv)
                        cur_k = pk
                    moves.reverse()
                    return d + 1, moves
                key = (ns, nn)
                if key not in dist:
                    dist[key] = d + 1
                    parent[key] = ((st, nxt), (b, u, v))
                    q.append(key)
    raise AssertionError("Infeasible bay")


def replay_moves_to_phase_moves(
    stacks: List[List[int]], moves: List[Tuple[int, int, int]]
) -> List[Tuple[int, int, int, int]]:
    N = sum(len(st) for st in stacks)
    cur = [list(st) for st in stacks]
    phase = 1
    out: List[Tuple[int, int, int, int]] = []

    def drain() -> None:
        nonlocal phase
        while phase <= N:
            hit = False
            for st in cur:
                if st and st[-1] == phase:
                    st.pop()
                    phase += 1
                    hit = True
                    break
            if not hit:
                break

    drain()
    for b, u, v in moves:
        got = cur[u].pop()
        assert got == b
        cur[v].append(b)
        out.append((phase, b, u, v))
        drain()
    assert phase == N + 1
    return out


def check_ground_truth_plan_satisfies_v5(
    stacks: List[List[int]],
    max_h: int,
    phase_moves: List[Tuple[int, int, int, int]],
    tdp: Path,
    tag: str,
) -> bool:
    lb1 = ub.compute_lb1(stacks)
    k_sol = len(phase_moves) - lb1
    if k_sol < 0:
        return False
    cnf, meta = encode_bk_v5_cnf(stacks, max_h, k_sol, return_varmap=True)
    blk_moves: Dict[int, List[Tuple[int, int, int]]] = {}
    for ph, b, u, v in phase_moves:
        blk_moves.setdefault(b, []).append((ph, u, v))
    for x in range(1, meta["N"] + 1):
        ms = blk_moves.get(x, [])
        cnt = len(ms)
        if meta["is_bad"][x]:
            if cnt < 1 or ms[0][0] > meta["min_below"][x]:
                return False
            e1, e2 = (cnt >= 2), (cnt >= 3)
            if meta["ex1"][x] > 0:
                cnf.add(meta["ex1"][x] if e1 else -meta["ex1"][x])
            if meta["ex2"][x] > 0:
                cnf.add(meta["ex2"][x] if e2 else -meta["ex2"][x])
            p1, _, d1_val = ms[0]
            for p in range(1, meta["min_below"][x]):
                v = meta["p1_le_var"][(x, p)]
                cnf.add(v if p1 <= p else -v)
            for s in range(meta["S"]):
                if s != meta["init_stack"][x]:
                    v = meta["d1"][(x, s)]
                    cnf.add(v if s == d1_val else -v)
            if e1 and k_sol >= 1:
                p2, _, d2_val = ms[1]
                if p2 > x - 1:
                    return False
                for p in range(1, x - 1):
                    v = meta["p2_le_var"][(x, p)]
                    cnf.add(v if p2 <= p else -v)
                for s in range(meta["S"]):
                    v = meta["d2"][(x, s)]
                    cnf.add(v if s == d2_val else -v)
        else:
            e1, e2 = (cnt >= 1), (cnt >= 2)
            if meta["ex1"][x] > 0:
                cnf.add(meta["ex1"][x] if e1 else -meta["ex1"][x])
            if meta["ex2"][x] > 0:
                cnf.add(meta["ex2"][x] if e2 else -meta["ex2"][x])
            if e1 and k_sol >= 1:
                p1, _, d1_val = ms[0]
                if p1 > x - 1:
                    return False
                for p in range(1, x - 1):
                    v = meta["p1_le_var"][(x, p)]
                    cnf.add(v if p1 <= p else -v)
                for s in range(meta["S"]):
                    if s != meta["init_stack"][x]:
                        v = meta["d1"][(x, s)]
                        cnf.add(v if s == d1_val else -v)
    cnf_p = tdp / f"gt_{tag}.cnf"
    cnf.write_dimacs(cnf_p)
    proc = subprocess.run([str(CADICAL), "-q", str(cnf_p)], capture_output=True, timeout=30)
    return proc.returncode == 10


def _worker_tiny_v5(args: Tuple[int, List[Tuple[int, int, int, int, List[List[int]]]]]) -> dict:
    chunk_id, jobs = args
    sound_ok = 0
    gt_ok = 0
    inc_ok = 0
    false_unsats = []
    gt_fails = []
    k0_elig = k0_ref = 0
    k1_elig = k1_ref = 0
    k2_elig = k2_ref = 0
    mutant_checks = {}

    with tempfile.TemporaryDirectory(prefix=f"v5_tiny_c{chunk_id}_") as td:
        tdp = Path(td)
        for bi, S, N, max_h, stacks in jobs:
            lb1 = ub.compute_lb1(stacks)
            opt, opt_moves = bfs_exact_with_plan(stacks, max_h)
            if bi < 50:
                if not replay_incumbent_verify_ubrp(stacks, max_h, opt_moves):
                    raise RuntimeError(f"Incumbent replay failed on bay {bi}")
                inc_ok += 1
            pm = replay_moves_to_phase_moves(stacks, opt_moves)
            if check_ground_truth_plan_satisfies_v5(stacks, max_h, pm, tdp, f"b{bi}"):
                gt_ok += 1
            else:
                gt_fails.append(bi)

            k_true = opt - lb1
            cb_s, _ = encode_bk_v5_cnf(stacks, max_h, k_true)
            cnf_s = tdp / f"s_{bi}.cnf"
            lrat_s = tdp / f"s_{bi}.lrat"
            cb_s.write_dimacs(cnf_s)
            st_s, _, _, _ = prev_bk.run_cadical_strict_nonempty_lrat(cnf_s, lrat_s, timeout_sec=30)
            if st_s == "SAT":
                sound_ok += 1
            else:
                false_unsats.append(bi)

            if opt > lb1:
                k_ref = opt - 1 - lb1
                if k_ref == 0:
                    k0_elig += 1
                elif k_ref == 1:
                    k1_elig += 1
                else:
                    k2_elig += 1
                cb_u, _ = encode_bk_v5_cnf(stacks, max_h, k_ref)
                cnf_u = tdp / f"u_{bi}.cnf"
                lrat_u = tdp / f"u_{bi}.lrat"
                cb_u.write_dimacs(cnf_u)
                st_u, _, sz_u, msg_u = prev_bk.run_cadical_strict_nonempty_lrat(cnf_u, lrat_u, timeout_sec=30)
                if st_u == "UNSAT":
                    if sz_u <= 0 or "steps=0" in msg_u:
                        raise RuntimeError(f"Empty proof on bay {bi}")
                    if k_ref == 0:
                        k0_ref += 1
                    elif k_ref == 1:
                        k1_ref += 1
                        if chunk_id == 0 and not mutant_checks:
                            ok_up, msg_up = run_upstream_lrat_check(cnf_u, lrat_u)
                            if not ok_up:
                                raise RuntimeError(f"Upstream lrat-check failed on valid bay {bi}: {msg_up}")
                            raw_lrat = lrat_u.read_text(encoding="utf-8")
                            lines = [ln for ln in raw_lrat.splitlines() if ln.strip()]
                            m1 = tdp / "mut1.lrat"
                            m1.write_text("\n".join(lines[:-1]) + "\n", encoding="utf-8")
                            m2 = tdp / "mut2.lrat"
                            toks = lines[-1].split()
                            m2.write_text("\n".join(lines[:-1] + [" ".join(toks[:3] + ["0"])]) + "\n", encoding="utf-8")
                            m3 = tdp / "mut3.lrat"
                            m3.write_text("\n".join(lines[:-1] + [toks[0] + " 0 999999 0"]) + "\n", encoding="utf-8")
                            r1 = subprocess.run([str(LRAT_VERIFY), str(cnf_u), str(m1)], capture_output=True)
                            r2 = subprocess.run([str(LRAT_VERIFY), str(cnf_u), str(m2)], capture_output=True)
                            r3 = subprocess.run([str(LRAT_VERIFY), str(cnf_u), str(m3)], capture_output=True)
                            u1, _ = run_upstream_lrat_check(cnf_u, m1)
                            u2, _ = run_upstream_lrat_check(cnf_u, m2)
                            u3, _ = run_upstream_lrat_check(cnf_u, m3)
                            mutant_checks = {
                                "source_bay": bi,
                                "k_refuted": 1,
                                "lrat_bytes": sz_u,
                                "valid_upstream_lrat_check_ok": ok_up,
                                "lrat_verify_rejected": {
                                    "truncated": r1.returncode != 0,
                                    "dropped_hint": r2.returncode != 0,
                                    "bogus_id": r3.returncode != 0,
                                },
                                "upstream_lrat_check_rejected": {
                                    "truncated": not u1,
                                    "dropped_hint": not u2,
                                    "bogus_id": not u3,
                                },
                            }
                    else:
                        k2_ref += 1

    return {
        "n": len(jobs),
        "sound_ok": sound_ok,
        "gt_ok": gt_ok,
        "inc_ok": inc_ok,
        "false_unsats": false_unsats,
        "gt_fails": gt_fails,
        "k0_elig": k0_elig,
        "k0_ref": k0_ref,
        "k1_elig": k1_elig,
        "k1_ref": k1_ref,
        "k2_elig": k2_elig,
        "k2_ref": k2_ref,
        "mutant_checks": mutant_checks,
    }


def _worker_ex2_v5(args: Tuple[int, int, int]) -> dict:
    chunk_id, seed, n_plans = args
    rng = random.Random(seed)
    tested = 0
    passed = 0
    ex2_ge1 = 0
    ex2_ge2 = 0
    fails = []
    with tempfile.TemporaryDirectory(prefix=f"v5_ex2_c{chunk_id}_") as td:
        tdp = Path(td)
        attempts = 0
        while tested < n_plans and attempts < n_plans * 5:
            attempts += 1
            S, N, H = rng.choice([(3, 7, 3), (4, 9, 3), (4, 10, 4), (5, 12, 4), (5, 15, 5), (6, 18, 5)])
            perm = list(range(1, N + 1))
            rng.shuffle(perm)
            stacks = [[] for _ in range(S)]
            for b in perm:
                cands = [s for s in range(S) if len(stacks[s]) < H]
                stacks[rng.choice(cands)].append(b)
            cur = [list(st) for st in stacks]
            pm: List[Tuple[int, int, int, int]] = []
            phase = 1
            ok_plan = True
            steps = 0
            while phase <= N and steps < 250:
                ret_s = [s for s in range(S) if cur[s] and cur[s][-1] == phase]
                if ret_s:
                    cur[ret_s[0]].pop()
                    phase += 1
                    continue
                p_stack = [s for s in range(S) if phase in cur[s]][0]
                if rng.random() < 0.40:
                    srcs = [s for s in range(S) if cur[s] and cur[s][-1] != phase]
                    u = rng.choice(srcs) if srcs else p_stack
                else:
                    u = p_stack
                dsts = [s for s in range(S) if s != u and len(cur[s]) < H]
                if not dsts:
                    ok_plan = False
                    break
                v = rng.choice(dsts)
                b = cur[u].pop()
                if b == phase:
                    ok_plan = False
                    break
                cur[v].append(b)
                pm.append((phase, b, u, v))
                steps += 1
            if not ok_plan or phase <= N:
                continue
            blk_cnt: Dict[int, int] = {}
            for _, b, _, _ in pm:
                blk_cnt[b] = blk_cnt.get(b, 0) + 1
            bad_set = set()
            for st in stacks:
                if not st:
                    continue
                rmin = st[0]
                for idx_b, bv in enumerate(st):
                    if idx_b == 0 or bv < rmin:
                        rmin = bv
                    else:
                        bad_set.add(bv)
            ex2_cnt = sum(1 for x in range(1, N + 1) if (blk_cnt.get(x, 0) >= 3 if x in bad_set else blk_cnt.get(x, 0) >= 2))
            tested += 1
            if ex2_cnt >= 1:
                ex2_ge1 += 1
            if ex2_cnt >= 2:
                ex2_ge2 += 1
            if check_ground_truth_plan_satisfies_v5(stacks, H, pm, tdp, f"r{tested}"):
                passed += 1
            else:
                fails.append(tested)
    return {"tested": tested, "passed": passed, "ex2_ge1": ex2_ge1, "ex2_ge2": ex2_ge2, "fails": fails}


def _worker_caserta_certs_v5(args: Tuple[int, List[str]]) -> dict:
    chunk_id, cert_paths = args
    tested = 0
    passed = 0
    fails = []
    with tempfile.TemporaryDirectory(prefix=f"v5_cas_c{chunk_id}_") as td:
        tdp = Path(td)
        for cp_str in cert_paths:
            cp = Path(cp_str)
            stem = cp.name.replace("_H+2.cert.gz", "")
            cls, idx = stem.split("_")
            stacks = load_caserta(DATA_DIR / f"data{cls}-{idx}.dat")
            max_h = max(len(st) for st in stacks) + 2
            with gzip.open(cp, "rt", encoding="utf-8") as f:
                text = f.read()
            cur = [list(st) for st in stacks]
            pm: List[Tuple[int, int, int, int]] = []
            phase = 1
            for ln in text.splitlines():
                p = ln.strip().split()
                if not p:
                    continue
                if p[0] == "REL":
                    b, u, v = int(p[1]), int(p[2]), int(p[3])
                    got = cur[u].pop()
                    assert got == b
                    cur[v].append(b)
                    pm.append((phase, b, u, v))
                elif p[0] == "RET":
                    b, s = int(p[1]), int(p[2])
                    got = cur[s].pop()
                    assert got == b == phase
                    phase += 1
            tested += 1
            if check_ground_truth_plan_satisfies_v5(stacks, max_h, pm, tdp, f"{cls}_{idx}"):
                passed += 1
            else:
                fails.append(cp.name)
    return {"tested": tested, "passed": passed, "fails": fails}


def main() -> int:
    n_workers = min(8, mp.cpu_count())
    drat_commit = subprocess.run(
        ["git", "-C", str(BOLD / "tools/drat-trim"), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
    ).stdout.strip()
    lrat_check_c_sha = hashlib.sha256((BOLD / "tools/drat-trim/lrat-check.c").read_bytes()).hexdigest()
    lrat_verify_c_sha = hashlib.sha256((BOLD / "lrat_verify.c").read_bytes()).hexdigest()

    # 1. Gate 1: 2,000 random tiny/tight-H bays (free SAT + exact BFS ground-truth clause audit + 50 incumbents + 3 dual mutants)
    rng = random.Random(2026120605)
    configs = [(3, 7, 3), (3, 8, 4), (3, 9, 4), (4, 9, 3), (4, 10, 4), (4, 11, 4), (4, 12, 4), (5, 11, 3)]
    total_tiny = 2000
    jobs_tiny = []
    for bi in range(total_tiny):
        S, N, max_h = configs[bi % len(configs)]
        perm = list(range(1, N + 1))
        rng.shuffle(perm)
        stacks = [[] for _ in range(S)]
        for b in perm:
            cands = [s for s in range(S) if len(stacks[s]) < max_h]
            stacks[rng.choice(cands)].append(b)
        jobs_tiny.append((bi, S, N, max_h, stacks))

    with mp.Pool(n_workers) as pool:
        res_tiny = pool.map(_worker_tiny_v5, [(ci, jobs_tiny[ci::n_workers]) for ci in range(n_workers)])

    mutant_checks = next((r["mutant_checks"] for r in res_tiny if r["mutant_checks"]), {})
    tiny_summary = {
        "total_bays": sum(r["n"] for r in res_tiny),
        "sound_sat_at_opt_true": sum(r["sound_ok"] for r in res_tiny),
        "ground_truth_bfs_clause_audit_pass": sum(r["gt_ok"] for r in res_tiny),
        "false_unsats": sum(len(r["false_unsats"]) for r in res_tiny),
        "gt_clause_violations": sum(len(r["gt_fails"]) for r in res_tiny),
        "incumbent_replayed_verify_ubrp_pass": sum(r["inc_ok"] for r in res_tiny),
        "k0_refute_eligible": sum(r["k0_elig"] for r in res_tiny),
        "k0_refuted_nonempty_lrat": sum(r["k0_ref"] for r in res_tiny),
        "k1_refute_eligible": sum(r["k1_elig"] for r in res_tiny),
        "k1_refuted_nonempty_lrat": sum(r["k1_ref"] for r in res_tiny),
        "k2plus_refute_eligible": sum(r["k2_elig"] for r in res_tiny),
        "k2plus_refuted_nonempty_lrat": sum(r["k2_ref"] for r in res_tiny),
        "k1_real_proof_dual_mutant_checks": mutant_checks,
    }
    if tiny_summary["false_unsats"] > 0 or tiny_summary["gt_clause_violations"] > 0:
        raise RuntimeError(f"v5 TINY BAY SOUNDNESS FAILURE: {tiny_summary}")
    print(
        f"[GATE 1: 2,000 TINY/TIGHT-H BAYS] free_sat={tiny_summary['sound_sat_at_opt_true']}/{tiny_summary['total_bays']} "
        f"gt_bfs={tiny_summary['ground_truth_bfs_clause_audit_pass']}/{tiny_summary['total_bays']} "
        f"inc={tiny_summary['incumbent_replayed_verify_ubrp_pass']}/50 | "
        f"k=0: {tiny_summary['k0_refuted_nonempty_lrat']}/{tiny_summary['k0_refute_eligible']} | "
        f"k=1: {tiny_summary['k1_refuted_nonempty_lrat']}/{tiny_summary['k1_refute_eligible']} | "
        f"k>=2: {tiny_summary['k2plus_refuted_nonempty_lrat']}/{tiny_summary['k2plus_refute_eligible']}",
        flush=True,
    )

    # 2. Gate 2: 500 ex2-heavy random legal plans
    per_w = 500 // n_workers
    rem_w = 500 - per_w * n_workers
    with mp.Pool(n_workers) as pool:
        res_ex2 = pool.map(_worker_ex2_v5, [(ci, 888000 + ci, per_w + (1 if ci < rem_w else 0)) for ci in range(n_workers)])
    ex2_summary = {
        "tested": sum(r["tested"] for r in res_ex2),
        "passed": sum(r["passed"] for r in res_ex2),
        "plans_with_ex2_ge1": sum(r["ex2_ge1"] for r in res_ex2),
        "plans_with_ex2_ge2": sum(r["ex2_ge2"] for r in res_ex2),
        "fails": sum(len(r["fails"]) for r in res_ex2),
    }
    if ex2_summary["fails"] > 0:
        raise RuntimeError(f"v5 EX2 SOUNDNESS FAILURE: {ex2_summary}")
    print(f"[GATE 2: 500 EX2-HEAVY PLANS] {ex2_summary['passed']}/{ex2_summary['tested']} PASS (ex2>=1: {ex2_summary['plans_with_ex2_ge1']}, ex2>=2: {ex2_summary['plans_with_ex2_ge2']})", flush=True)

    # 3. Gate 3: ALL 840 Caserta H+2 certs across 21 classes + 40 Studio 6-10 H+2 optimal/best .sols
    certs = sorted(str(p) for p in CERTS_DIR.glob("*_H+2.cert.gz"))
    with mp.Pool(n_workers) as pool:
        res_cas = pool.map(_worker_caserta_certs_v5, [(ci, certs[ci::n_workers]) for ci in range(n_workers)])
    cas840_tested = sum(r["tested"] for r in res_cas)
    cas840_passed = sum(r["passed"] for r in res_cas)
    cas840_fails = [x for r in res_cas for x in r["fails"]]
    if cas840_fails:
        raise RuntimeError(f"v5 CASERTA 840 FAILURE: {cas840_fails[:5]}")

    studio40_tested = 0
    studio40_passed = 0
    with tempfile.TemporaryDirectory(prefix="v5_s40_") as td:
        tdp = Path(td)
        with tarfile.open(SOLS_6_10_TAR, "r:gz") as tf:
            for mem in sorted(tf.getmembers(), key=lambda x: x.name):
                if not mem.name.endswith(".sol"):
                    continue
                iid = Path(mem.name).stem.replace("data", "").replace(".h2", "")
                stacks = load_caserta(DATA_DIR / f"data{iid}.dat")
                cur = [list(st) for st in stacks]
                pm_s: List[Tuple[int, int, int, int]] = []
                cp = 1
                for ln in tf.extractfile(mem).read().decode("utf-8").splitlines():
                    parts = ln.strip().split()
                    if not parts:
                        continue
                    if parts[0] == "REL":
                        u, v = int(parts[1]), int(parts[2])
                        b = cur[u].pop()
                        cur[v].append(b)
                        pm_s.append((cp, b, u, v))
                    elif parts[0] == "RET":
                        s, blk = int(parts[1]), int(parts[2])
                        got = cur[s].pop()
                        assert got == blk == cp
                        cp += 1
                studio40_tested += 1
                if not check_ground_truth_plan_satisfies_v5(stacks, 8, pm_s, tdp, f"s_{iid}"):
                    raise RuntimeError(f"v5 STUDIO 6-10 FAILURE on {iid}")
                studio40_passed += 1
    print(f"[GATE 3: CASERTA CERTS] 840-class={cas840_passed}/{cas840_tested} PASS | studio-6-10={studio40_passed}/{studio40_tested} PASS", flush=True)

    # 4. Rung 2f (LL-64 R041608_0380_004 k=0) + Caserta 6-10 H+2 full v5 suite with DUAL LRAT verification!
    with tempfile.TemporaryDirectory(prefix="v5_caserta_dual_") as td:
        tdp = Path(td)
        ll64_path = BOLD / "ll64/R041608_0380_004.dat"
        ll_res = {}
        if ll64_path.exists():
            ll_stacks = load_caserta(ll64_path)
            cb_ll, _ = encode_bk_v5_cnf(ll_stacks, 8, 0, height_stride=8, dense_prefix=20)
            cnf_ll = tdp / "ll64_0380_004_k0.cnf"
            lrat_ll = tdp / "ll64_0380_004_k0.lrat"
            cb_ll.write_dimacs(cnf_ll)
            d_ll = run_cadical_dual_lrat(cnf_ll, lrat_ll, timeout_sec=60, check_upstream=True)
            ll_res = {
                "instance": "R041608_0380_004",
                "k": 0,
                "cnf_vars": cb_ll.nvars,
                "cnf_clauses": len(cb_ll.clauses),
                **d_ll,
            }
            print(f"[RUNG 2f LL-64 DUAL-VERIFIED] {ll_res['status']} {ll_res['lrat_bytes']}B lrat_verify=OK upstream_lrat_check={ll_res['upstream_lrat_check_ok']}", flush=True)

        caserta_probes = []
        probe_specs = [
            # 4 regenerated (superseding v2 ledger entries)
            ("6-10-25", [1, 2], "closed_supersede_v2"),
            ("6-10-37", [1, 2], "closed_supersede_v2"),
            ("6-10-29", [2, 3], "closed_supersede_v2"),
            ("6-10-5", [2, 3], "closed_supersede_v2"),
            # Remaining 8 closed bays from 12-bay suite (including 6-10-9 & 6-10-13!)
            ("6-10-16", [2, 3], "closed_suite"),
            ("6-10-17", [2, 3], "closed_suite"),
            ("6-10-18", [2, 3], "closed_suite"),
            ("6-10-4", [2, 3], "closed_suite"),
            ("6-10-9", [3, 4], "closed_suite_new_v5"),
            ("6-10-13", [3, 4], "closed_suite_new_v5"),
            ("6-10-14", [3, 4], "closed_suite"),
            ("6-10-26", [3, 4], "closed_suite"),
            # All 4 open-in-our-ledger bays (strictly 'open in our ledger', provisional pending Astra replay)
            ("6-10-19", [5, 6, 7], "open_in_our_ledger"),      # B=36, UB=43 -> <=41, <=42 (UB-1!), <=43 (UB ctrl)
            ("6-10-32", [4, 5, 6], "open_in_our_ledger"),      # B=41, UB=47 -> <=45, <=46 (UB-1), <=47 (UB ctrl)
            ("6-10-15", [6, 7, 8], "open_in_our_ledger"),      # B=35, UB=43 -> <=41, <=42 (UB-1), <=43 (UB ctrl)
            ("6-10-30", [8, 9, 10], "open_in_our_ledger"),     # B=33, UB=43 -> <=41, <=42 (UB-1), <=43 (UB ctrl)
        ]
        for iid, k_list, group in probe_specs:
            stacks = load_caserta(DATA_DIR / f"data{iid}.dat")
            for k_val in k_list:
                cb_c, meta_c = encode_bk_v5_cnf(stacks, 8, k_val)
                cnf_c = tdp / f"{iid}_k{k_val}.cnf"
                lrat_c = tdp / f"{iid}_k{k_val}.lrat"
                cb_c.write_dimacs(cnf_c)
                try:
                    d_c = run_cadical_dual_lrat(cnf_c, lrat_c, timeout_sec=60, check_upstream=True)
                except subprocess.TimeoutExpired:
                    d_c = {
                        "status": "TIMEOUT_60S",
                        "solve_sec": 60.0,
                        "lrat_bytes": 0,
                        "lrat_verify_msg": "TIMEOUT",
                        "lrat_sha256": "",
                        "upstream_lrat_check_ok": None,
                        "upstream_lrat_check_msg": "TIMEOUT",
                    }
                rec = {
                    "instance_id": iid,
                    "group": group,
                    "lb1": meta_c["lb1"],
                    "k": k_val,
                    "target_ub": meta_c["lb1"] + k_val,
                    "cnf_vars": cb_c.nvars,
                    "cnf_clauses": len(cb_c.clauses),
                    **d_c,
                }
                caserta_probes.append(rec)
                print(
                    f"[CASERTA v5 DUAL] {iid} k={k_val} (<={meta_c['lb1']+k_val}): {rec['status']} "
                    f"lrat={rec['lrat_bytes']}B up_ok={rec['upstream_lrat_check_ok']} {rec['upstream_lrat_check_msg']}",
                    flush=True,
                )

    report = {
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "host": "MacBook (Joan Gemini Lead, non-timing functional verification — v5 complete 4-case source-stack LIFO + Stay-DAG; strictly provisional pending Astra clean-room replay)",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "checkers": {
            "cadical_version": "3.1.0",
            "lrat_verify_c_sha256": lrat_verify_c_sha,
            "upstream_drat_trim_repo": "https://github.com/marijnheule/drat-trim",
            "upstream_drat_trim_commit": drat_commit,
            "upstream_lrat_check_c_sha256": lrat_check_c_sha,
        },
        "rung1f_v5_tiny_bays": tiny_summary,
        "gate2_ex2_heavy_plans": ex2_summary,
        "gate3_caserta_certs": {
            "all_21_classes_h2_certs": f"{cas840_passed}/{cas840_tested}",
            "studio_6_10_h2_opt_best_sols": f"{studio40_passed}/{studio40_tested}",
        },
        "rung2f_v5_ll64_0380_004_dual_lrat": ll_res,
        "caserta_6_10_h2_v5_dual_lrat_probes": caserta_probes,
    }
    out_p = BOLD / "bold_rung1f_v5_bk_report_2026-12-06.json"
    out_p.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"WROTE {out_p} sha256={hashlib.sha256(out_p.read_bytes()).hexdigest()}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
