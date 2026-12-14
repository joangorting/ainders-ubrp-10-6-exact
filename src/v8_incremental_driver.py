#!/usr/bin/env python3
"""
Incremental Cadical195 CEGAR driver for the audited v8_ghost_rankl.py encoder.

Key properties:
- Zero changes to frozen audited v8_ghost_rankl.py (imports all encoding, oracle,
  LRAT certification, and k_ub positive control functions directly).
- Keeps learned clauses, VSIDS activity, and phase-saving state across CEGAR rounds
  using pysat.solvers.Cadical195.
- Saves full checkpoint keys (pairs, heights, rank_arcs, lifo_cuts) after every round
  and supports loading full checkpoint keys via --warm-keys.
- On UNSAT, regenerates a fresh clean DIMACS CNF from frozen v8_ghost_rankl.py +
  recorded keys and runs dual-checked LRAT (lrat_verify + drat-trim/lrat-check)
  plus automatic k_ub incumbent positive control.
"""
from __future__ import annotations

import argparse
import collections
import gzip
import json
import shutil
import sys
import tempfile
import threading
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Optional, Sequence

from pysat.solvers import Cadical195

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import v8_ghost_rankl as v8


def save_keys_json(path: Path, iid: str, k: int, rmax: int, ctx: v8.V8Ctx) -> None:
    path.write_text(
        json.dumps(
            {
                "iid": iid,
                "k": k,
                "rmax": rmax,
                "pairs": [list(x) for x in ctx.pair_keys_order],
                "heights": [list(x) for x in ctx.height_keys_order],
                "rank_arcs": [[ak, list(px), list(py)] for ak, px, py in ctx.rank_arc_keys_order],
                "lifo_cuts": [list(x) for x in ctx.lifo_cut_keys_order],
            },
            indent=1,
        )
        + "\n"
    )


def solve_v8_incremental(
    iid: str,
    stacks: Sequence[Sequence[int]],
    H: int,
    k: int,
    max_rounds: int = 80,
    round_timeout: int = 1800,
    wall_cap: int = 7200,
    lrat_timeout: int = 3600,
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
    lb1 = v8.compute_lb1(stacks)
    sound_rmax_val = lb1 + k
    eff_rmax = sound_rmax_val if rmax is None else int(rmax)
    is_sound_rmax = eff_rmax >= sound_rmax_val

    cnf, meta = v8.encode_v8(stacks, H, k)
    ctx = v8.V8Ctx(cnf, meta, stacks, rmax=eff_rmax)

    h_cl_init = ctx.add_height_all(H) if eager_height else 0
    tr_fam, tr_cl = ctx.add_static_tr() if static_tr else (0, 0)

    warm_loaded = {"pairs": 0, "heights": 0, "rank_arcs": 0, "lifo_cuts": 0}
    if warm_keys_path and warm_keys_path.exists():
        kd = json.loads(warm_keys_path.read_text())
        for tup in kd.get("keys", kd.get("pairs", [])):
            a, tA, c, tC, s = int(tup[0]), str(tup[1]), int(tup[2]), str(tup[3]), int(tup[4])
            if ctx.add_pair(a, tA, c, tC, s):
                warm_loaded["pairs"] += 1
        for tup in kd.get("heights", []):
            s, p = int(tup[0]), int(tup[1])
            if (s, p) not in ctx.height_keys:
                ctx.add_height_boundary(H, s, p)
                warm_loaded["heights"] += 1
        for tup in kd.get("rank_arcs", []):
            ak, px, py = str(tup[0]), tuple(tup[1]), tuple(tup[2])
            if ctx.add_rank_arc(ak, px, py):
                warm_loaded["rank_arcs"] += 1
        for tup in kd.get("lifo_cuts", []):
            a, tA, c, tC, s = int(tup[0]), str(tup[1]), int(tup[2]), str(tup[3]), int(tup[4])
            if ctx.add_exact_lifo_cut(a, tA, c, tC, s):
                warm_loaded["lifo_cuts"] += 1

    if out_dir is not None:
        out_dir.mkdir(parents=True, exist_ok=True)

    if verbose:
        print(
            f"[v8-inc {iid} k={k} <= {lb1+k}] S={ctx.S} N={ctx.N} H={H} lb1={lb1} RMAX={eff_rmax} "
            f"(sound={is_sound_rmax}) vars={cnf.nvars} cl={len(cnf.clauses)} tr=({tr_fam},{tr_cl}) warm={warm_loaded}",
            flush=True,
        )

    rounds_log: List[dict] = []
    status = "MAX_ROUNDS_REACHED"
    real_plan = None
    last_diag = None

    solver = Cadical195()
    pushed = 0

    try:
        for rnd in range(1, max_rounds + 1):
            rem = wall_cap - (time.time() - t_start)
            if rem <= 5:
                status = "WALL_CAP_REACHED"
                break
            to_this = max(5, min(round_timeout, int(rem)))

            if len(cnf.clauses) > pushed:
                solver.append_formula(cnf.clauses[pushed:])
                pushed = len(cnf.clauses)

            t_r = time.time()
            sat = solver.solve()
            sec = time.time() - t_r

            if sat is False:
                status = "UNSAT" if is_sound_rmax else "DIAGNOSTIC_UNSAT_UNSOUND_RMAX"
                rounds_log.append(
                    {
                        "round": rnd,
                        "status": status,
                        "sec": round(sec, 2),
                        "pairs": len(ctx.pair_keys),
                        "heights": len(ctx.height_keys),
                        "rank_arcs": len(ctx.rank_arc_keys),
                        "lifo_cuts": len(ctx.lifo_cut_keys),
                        "vars": cnf.nvars,
                        "clauses": len(cnf.clauses),
                    }
                )
                if verbose:
                    print(
                        f"  R{rnd:02d} {status} {sec:.1f}s pairs={len(ctx.pair_keys)} "
                        f"h={len(ctx.height_keys)} arcs={len(ctx.rank_arc_keys)} "
                        f"cuts={len(ctx.lifo_cut_keys)} cl={len(cnf.clauses)}",
                        flush=True,
                    )
                break

            if sat is None:
                status = "ROUND_TIMEOUT"
                rounds_log.append({"round": rnd, "status": status, "sec": round(sec, 2)})
                if verbose:
                    print(f"  R{rnd:02d} {status} {sec:.1f}s", flush=True)
                break

            model = solver.get_model()
            m: Dict[int, bool] = {abs(lit): (lit > 0) for lit in model}
            stays, z_blocks, extras = v8.decode_v8(m, ctx)

            p_vio = v8.pair_violations(stays)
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

            h_vio = v8.height_violations(stays, ctx.S, ctx.N, H)
            h_new = 0
            h_cl = 0
            for s, p, _cnt in h_vio:
                if (s, p) not in ctx.height_keys:
                    h_cl += ctx.add_height_boundary(H, s, p)
                    h_new += 1

            a_new, a_cl = ctx.add_rank_arcs_from_stays(stays) if use_rank_arcs else (0, 0)

            o_verdict, o_res = v8.oracle_v8(stacks, H, stays, z_blocks)
            c_new = 0
            c_cl = 0
            core_summary: Dict[str, int] = {}

            if o_verdict == "REAL":
                real_plan = o_res
                status = "REAL_PLAN"
                rounds_log.append(
                    {
                        "round": rnd,
                        "status": "REAL_PLAN",
                        "sec": round(sec, 2),
                        "relocations": len(o_res),
                        "extras": extras,
                        "z_blocks": [],
                    }
                )
                if verbose:
                    print(
                        f"  R{rnd:02d} REAL_PLAN {sec:.1f}s relocations={len(o_res)} (<= {lb1+k})",
                        flush=True,
                    )
                break
            elif o_verdict == "CORES":
                kc = collections.Counter(v8.core_kind(ds) for ds, _ in o_res)
                core_summary = dict(kc)
                if use_exact_cuts:
                    for ds, _blk in o_res:
                        for item in ds:
                            if item[0] == "LIFO":
                                _, s_c, a_st, c_st = item
                                key_c = (a_st[0], a_st[1], c_st[0], c_st[1], s_c)
                                if key_c not in ctx.lifo_cut_keys:
                                    added_c = ctx.add_exact_lifo_cut(
                                        a_st[0], a_st[1], c_st[0], c_st[1], s_c
                                    )
                                    if added_c:
                                        c_new += 1
                                        c_cl += added_c

            last_diag = {
                "extras": extras,
                "z_blocks": z_blocks,
                "oracle_verdict": o_verdict,
                "core_kinds": core_summary,
            }
            rounds_log.append(
                {
                    "round": rnd,
                    "status": "SAT",
                    "sec": round(sec, 2),
                    "extras": extras,
                    "z_blocks": z_blocks,
                    "p_new": p_new,
                    "h_new": h_new,
                    "a_new": a_new,
                    "c_new": c_new,
                    "added_cl": p_cl + h_cl + a_cl + c_cl,
                    "oracle_verdict": o_verdict,
                    "core_kinds": core_summary,
                }
            )
            if verbose:
                print(
                    f"  R{rnd:02d} SAT {sec:.1f}s ex={extras} z={z_blocks} "
                    f"+p={p_new} +h={h_new} +arc={a_new} +cut={c_new} "
                    f"(+{p_cl+h_cl+a_cl+c_cl} cl) oracle={o_verdict} {core_summary}",
                    flush=True,
                )

            if out_dir is not None:
                save_keys_json(out_dir / f"keys_v8_{iid}_k{k}_ckpt.json", iid, k, eff_rmax, ctx)

            if p_new == 0 and h_new == 0 and a_new == 0 and c_new == 0:
                status = (
                    "STALLED_ON_Z_GHOST"
                    if z_blocks
                    else ("STALLED_ON_HEIGHT_OR_MIXED" if o_verdict == "CORES" else "STALLED_UNKNOWN")
                )
                break
    finally:
        solver.delete()

    result = {
        "schema": "v8_ghost_rankl_incremental_result_v1",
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
            "warm_loaded": warm_loaded,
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
        rp = out_dir / f"v8_realplan_{iid}_k{k}.json"
        rp.write_text(
            json.dumps({"iid": iid, "k": k, "relocations": len(real_plan), "plan": real_plan}, indent=2)
            + "\n"
        )
        result["real_plan_file"] = rp.name

    if status == "UNSAT" and certify_lrat:
        with tempfile.TemporaryDirectory(prefix=f"v8inc_lrat_{iid}_k{k}_") as td:
            tdp = Path(td)
            cnf_p = tdp / f"v8_{iid}_k{k}.cnf"
            cnf_reg, meta_reg = v8.encode_v8(stacks, H, k)
            ctx_reg = v8.V8Ctx(cnf_reg, meta_reg, stacks, rmax=eff_rmax)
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
            v8.write_dimacs(cnf_reg, cnf_p)
            cnf_sha = v8.sha256_file(cnf_p)

            lrat_p = tdp / f"v8_{iid}_k{k}.lrat"
            lrat_res = v8.certify_unsat_lrat(cnf_p, lrat_p, timeout_sec=lrat_timeout)
            lrat_res["cnf_sha256"] = cnf_sha
            lrat_res["cnf_regenerated_clean"] = True
            result["lrat"] = lrat_res

            if sol_path is not None and sol_path.exists():
                pm_file, pm_greedy, ub = v8.parse_sol(stacks, H, sol_path)
                k_ub = ub - lb1
                cnf_pc, meta_pc = v8.encode_v8(stacks, H, k_ub)
                ctx_pc = v8.V8Ctx(cnf_pc, meta_pc, stacks, rmax=lb1 + k_ub)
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
                rep = v8.fix_plan_v8(ctx_pc, pm_greedy, pin_ranks=True)
                pc_p = tdp / f"v8_posctl_{iid}_kub{k_ub}.cnf"
                v8.write_dimacs(cnf_pc, pc_p)
                pc_st, pc_sec = v8.solve_cnf_status(pc_p, timeout=600) if rep else ("NOT_REPRESENTABLE", 0.0)
                pc_ok = bool(rep and pc_st == "SAT")
                result["pos_ctrl_k_ub"] = {
                    "ub": ub,
                    "k_ub": k_ub,
                    "sol_file": str(sol_path),
                    "representable": rep,
                    "status": pc_st,
                    "sec": round(pc_sec, 2),
                    "ok": pc_ok,
                }
                if not pc_ok:
                    raise RuntimeError(
                        f"HARD KILL: v8 positive control FAILED on {iid} k_ub={k_ub}: {result['pos_ctrl_k_ub']}"
                    )

            if out_dir is not None:
                cnf_gz = out_dir / f"v8_{iid}_k{k}.cnf.gz"
                with cnf_p.open("rb") as sf, gzip.open(cnf_gz, "wb", compresslevel=6) as df:
                    shutil.copyfileobj(sf, df, length=1 << 20)
                lrat_gz = out_dir / f"v8_{iid}_k{k}.lrat.gz"
                if lrat_p.exists():
                    with lrat_p.open("rb") as sf, gzip.open(lrat_gz, "wb", compresslevel=1) as df:
                        shutil.copyfileobj(sf, df, length=1 << 20)
                keys_p = out_dir / f"keys_v8_{iid}_k{k}.json"
                save_keys_json(keys_p, iid, k, eff_rmax, ctx)
                result["artifacts"] = {
                    "cnf_gz": cnf_gz.name,
                    "lrat_gz": lrat_gz.name if lrat_gz.exists() else None,
                    "keys_json": keys_p.name,
                }
            lrat_p.unlink(missing_ok=True)

    if out_dir is not None:
        res_p = out_dir / f"result_v8_{iid}_k{k}.json"
        res_p.write_text(json.dumps(result, indent=2) + "\n")

    return result


def main() -> int:
    ap = argparse.ArgumentParser(description="Incremental Cadical195 v8 U-BRP CEGAR Driver")
    ap.add_argument("iid", help="Caserta instance ID, e.g. 10-6-33")
    ap.add_argument("k", type=int, help="Excess budget k (tests relocations <= lb1 + k)")
    ap.add_argument("--H", type=int, default=None)
    ap.add_argument("--rmax", type=int, default=None)
    ap.add_argument("--max-rounds", type=int, default=80)
    ap.add_argument("--round-timeout", type=int, default=1800)
    ap.add_argument("--wall-cap", type=int, default=7200)
    ap.add_argument("--lrat-timeout", type=int, default=3600)
    ap.add_argument("--warm-keys", type=Path, default=None)
    ap.add_argument("--no-static-tr", action="store_true")
    ap.add_argument("--eager-height", action="store_true")
    ap.add_argument("--no-rank-arcs", action="store_true")
    ap.add_argument("--no-exact-cuts", action="store_true")
    ap.add_argument("--no-lrat", action="store_true")
    ap.add_argument("--sol", type=Path, default=None)
    ap.add_argument("--out-dir", type=Path, default=HERE / "runs_inc")
    args = ap.parse_args()

    dat = v8.DATA_DIR / f"data{args.iid}.dat"
    stacks = v8.load_caserta(dat)
    H = (max(map(len, stacks)) + 2) if args.H is None else args.H
    sol_p = args.sol if args.sol is not None else v8.default_sol_for(args.iid)

    res = solve_v8_incremental(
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
