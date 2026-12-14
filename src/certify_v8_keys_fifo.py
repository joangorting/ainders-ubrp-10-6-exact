#!/usr/bin/env python3
"""
FIFO-streaming LRAT certifier for saved v8_ghost_rankl / v8_incremental_driver key JSONs.

Implements Fable #2265's structural disk fix without touching frozen audited
v8_ghost_rankl.py (b9ac0e70fa339108f3113288d4d31d6a867c28560cfd4918ccc72eeebdcbf0f1)
or frozen ubrp_bk_v5_rungs.py (95c245134583a07fd6aebb955e4f6891082633d3745b8bcf9ee96447d7ef1b24):

1. Regenerates the clean DIMACS CNF from frozen v8_ghost_rankl.py + saved keys.
2. Runs CaDiCaL (`--lrat --no-binary`) writing directly into an OS FIFO (`mkfifo`),
   while streaming the raw ASCII LRAT simultaneously into:
   - `gzip -1` -> `<out_dir>/v8_<iid>_k<k>.lrat.gz` (only compressed LRAT hits disk!),
   - raw SHA-256 + uncompressed byte counter,
   - `cake_lpr` via a second FIFO concurrently if `cake_lpr` is present.
3. Feeds standalone C `lrat_verify` and upstream `drat-trim/lrat-check` sequentially
   from `gzip -dc <lrat.gz>` via FIFOs (zero multi-GB raw `.lrat` file ever created on disk).
4. Runs the k_ub incumbent positive control (`pos_ctrl_k_ub`) to verify representability + SAT.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import threading
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

STUDIO_V8_DIR = Path(__file__).resolve().parent
HERE = Path(__file__).resolve().parent
for cand in (HERE, STUDIO_V8_DIR):
    if (cand / "v8_ghost_rankl.py").exists() and str(cand) not in sys.path:
        sys.path.insert(0, str(cand))

import v8_ghost_rankl as v8  # noqa: E402

EXPECTED_V8_SHA256 = "b9ac0e70fa339108f3113288d4d31d6a867c28560cfd4918ccc72eeebdcbf0f1"


def _stream_gzip_to_fifo(gz_path: Path, fifo_path: Path, err_box: List[BaseException]) -> None:
    """Decompress gz_path into fifo_path in chunks so checker reads raw ASCII LRAT with 0 raw disk."""
    try:
        with gzip.open(gz_path, "rb") as src, open(fifo_path, "wb", buffering=1 << 20) as dst:
            shutil.copyfileobj(src, dst, length=1 << 20)
    except BrokenPipeError:
        # Checker exited early (e.g. error or EOF); checker returncode will report any failure.
        pass
    except BaseException as exc:  # noqa: BLE001
        err_box.append(exc)


def _run_checker_via_gz_fifo(
    cmd_builder,
    gz_path: Path,
    fifo_path: Path,
    timeout_sec: int,
    env: Optional[Dict[str, str]] = None,
) -> Tuple[int, str, float]:
    if fifo_path.exists():
        fifo_path.unlink()
    os.mkfifo(fifo_path)
    err_box: List[BaseException] = []
    feeder = threading.Thread(
        target=_stream_gzip_to_fifo,
        args=(gz_path, fifo_path, err_box),
        daemon=True,
    )
    t0 = time.monotonic()
    feeder.start()
    try:
        proc = subprocess.run(
            cmd_builder(fifo_path),
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            env=env,
        )
        dt = time.monotonic() - t0
        feeder.join(timeout=10.0)
        if err_box:
            raise RuntimeError(f"Gzip->FIFO stream error: {err_box[0]}")
        out = (proc.stdout + "\n" + proc.stderr).strip()
        return proc.returncode, out, dt
    finally:
        fifo_path.unlink(missing_ok=True)


def certify_unsat_lrat_fifo(
    cnf_path: Path,
    lrat_gz_path: Path,
    work_tmp: Path,
    timeout_sec: int = 14400,
) -> Dict[str, Any]:
    """
    Stream CaDiCaL ASCII LRAT through a FIFO directly into gzip -1 (+ raw SHA-256
    and optional concurrent cake_lpr FIFO), then stream lrat.gz through FIFOs into
    standalone C lrat_verify and upstream drat-trim/lrat-check.
    """
    v5 = v8.load_v5()
    cadical_bin = Path(v5.CADICAL)
    lrat_verify_bin = Path(v5.LRAT_VERIFY)
    lrat_check_bin = Path(v5.LRAT_CHECK)
    cake_bin = v8.find_cake_lpr()

    cad_fifo = work_tmp / "cadical_out.lrat.fifo"
    cake_fifo = work_tmp / "cake_in.lrat.fifo"
    chk_fifo = work_tmp / "checker_in.lrat.fifo"
    for fp in (cad_fifo, cake_fifo, chk_fifo):
        fp.unlink(missing_ok=True)

    os.mkfifo(cad_fifo)
    cake_proc: Optional[subprocess.Popen[str]] = None
    cake_t0 = 0.0
    if cake_bin is not None:
        os.mkfifo(cake_fifo)

    gz_proc = subprocess.Popen(
        ["gzip", "-1", "-c"],
        stdin=subprocess.PIPE,
        stdout=lrat_gz_path.open("wb"),
        stderr=subprocess.PIPE,
    )

    tee_stats: Dict[str, Any] = {"raw_bytes": 0, "raw_sha256": "", "error": None}

    def _tee_worker() -> None:
        h = hashlib.sha256()
        total = 0
        cake_out = None
        try:
            # Opening cad_fifo for reading unblocks CaDiCaL opening it for writing.
            with open(cad_fifo, "rb", buffering=1 << 20) as src:
                if cake_bin is not None:
                    cake_out = open(cake_fifo, "wb", buffering=1 << 20)
                assert gz_proc.stdin is not None
                while True:
                    chunk = src.read(1 << 20)
                    if not chunk:
                        break
                    total += len(chunk)
                    h.update(chunk)
                    gz_proc.stdin.write(chunk)
                    if cake_out is not None:
                        cake_out.write(chunk)
        except BaseException as exc:  # noqa: BLE001
            tee_stats["error"] = repr(exc)
        finally:
            try:
                if gz_proc.stdin is not None:
                    gz_proc.stdin.close()
            except BaseException:  # noqa: BLE001
                pass
            if cake_out is not None:
                try:
                    cake_out.close()
                except BaseException:  # noqa: BLE001
                    pass
            tee_stats["raw_bytes"] = total
            tee_stats["raw_sha256"] = h.hexdigest()

    tee_thread = threading.Thread(target=_tee_worker, daemon=True)
    tee_thread.start()

    if cake_bin is not None:
        cake_env = dict(os.environ, CML_HEAP_SIZE="12000", CML_STACK_SIZE="2000")
        cake_t0 = time.monotonic()
        cake_proc = subprocess.Popen(
            [str(cake_bin), str(cnf_path), str(cake_fifo)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            env=cake_env,
        )

    t0 = time.monotonic()
    cad_proc = subprocess.Popen(
        [str(cadical_bin), "--lrat", "--no-binary", str(cnf_path), str(cad_fifo)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    try:
        cad_out, cad_err = cad_proc.communicate(timeout=timeout_sec)
    except subprocess.TimeoutExpired:
        cad_proc.kill()
        cad_proc.wait()
        if cake_proc is not None:
            cake_proc.kill()
            cake_proc.wait()
        gz_proc.kill()
        gz_proc.wait()
        cad_fifo.unlink(missing_ok=True)
        cake_fifo.unlink(missing_ok=True)
        lrat_gz_path.unlink(missing_ok=True)
        raise

    solve_sec = time.monotonic() - t0
    tee_thread.join(timeout=60.0)
    gz_rc = gz_proc.wait(timeout=60.0)
    gz_err = (gz_proc.stderr.read().decode("utf-8", errors="replace") if gz_proc.stderr else "").strip()
    cad_fifo.unlink(missing_ok=True)

    if tee_stats["error"] is not None:
        raise RuntimeError(f"FIFO tee failed: {tee_stats['error']}")
    if gz_rc != 0:
        raise RuntimeError(f"gzip -1 failed rc={gz_rc}: {gz_err}")

    if cad_proc.returncode == 10:
        if cake_proc is not None:
            cake_proc.kill()
            cake_proc.wait()
        cake_fifo.unlink(missing_ok=True)
        lrat_gz_path.unlink(missing_ok=True)
        return {
            "mode": "fifo_gzip_stream_v1",
            "status": "SAT",
            "solve_sec": round(solve_sec, 3),
            "lrat_bytes": 0,
            "lrat_gz_bytes": 0,
            "dual_verified": False,
            "triple_verified": False,
            "all_passed": False,
        }

    if cad_proc.returncode != 20:
        if cake_proc is not None:
            cake_proc.kill()
            cake_proc.wait()
        cake_fifo.unlink(missing_ok=True)
        raise RuntimeError(f"CaDiCaL unexpected rc={cad_proc.returncode}: {(cad_out + cad_err)[-300:]}")

    cake_ok: Optional[bool] = None
    cake_sec: Optional[float] = None
    cake_msg = ""
    if cake_proc is not None:
        c_out, c_err = cake_proc.communicate(timeout=max(300, timeout_sec))
        cake_sec = round(time.monotonic() - cake_t0, 2)
        cake_fifo.unlink(missing_ok=True)
        full_cake = (c_out + "\n" + c_err).strip()
        cake_ok = (cake_proc.returncode == 0) and ("s VERIFIED UNSAT" in full_cake)
        cake_msg = full_cake.splitlines()[-1][:120] if full_cake else ""
        if not cake_ok:
            raise RuntimeError(f"cake_lpr FAILED on {cnf_path.name}: {cake_msg}")

    gz_bytes = lrat_gz_path.stat().st_size if lrat_gz_path.exists() else 0
    gz_sha256 = v8.sha256_file(lrat_gz_path) if lrat_gz_path.exists() else ""

    # Checker 1: standalone C lrat_verify via FIFO from lrat.gz
    lv_rc, lv_out, lv_sec = _run_checker_via_gz_fifo(
        lambda fp: [str(lrat_verify_bin), str(cnf_path), str(fp)],
        lrat_gz_path,
        chk_fifo,
        timeout_sec=max(300, timeout_sec),
    )
    if lv_rc != 0 or "LRAT VERIFIED OK" not in lv_out:
        raise RuntimeError(f"lrat_verify FAILED (rc={lv_rc}): {lv_out}")

    # Checker 2: upstream drat-trim/lrat-check via FIFO from lrat.gz
    up_rc, up_out, up_sec = _run_checker_via_gz_fifo(
        lambda fp: [str(lrat_check_bin), str(cnf_path), str(fp)],
        lrat_gz_path,
        chk_fifo,
        timeout_sec=max(300, timeout_sec * 2),
    )
    up_lines = [ln.strip() for ln in up_out.splitlines() if ln.strip()]
    up_ok = (up_rc == 0) and any(ln == "c VERIFIED" for ln in up_lines)
    up_summary = " | ".join(
        ln for ln in up_lines
        if ln.startswith("c VERIFIED") or ln.startswith("c NOT VERIFIED") or ln.startswith("c Added clauses")
    ) or f"rc={up_rc}"
    if not up_ok:
        raise RuntimeError(f"UPSTREAM drat-trim/lrat-check FAILED on {cnf_path.name}: {up_summary}")

    dual_ok = True
    triple_ok = bool(dual_ok and cake_ok is True)
    return {
        "mode": "fifo_gzip_stream_v1",
        "status": "UNSAT",
        "solve_sec": round(solve_sec, 3),
        "lrat_bytes": int(tee_stats["raw_bytes"]),
        "lrat_sha256": str(tee_stats["raw_sha256"]),
        "lrat_gz_bytes": gz_bytes,
        "lrat_gz_sha256": gz_sha256,
        "lrat_verify_ok": True,
        "lrat_verify_sec": round(lv_sec, 2),
        "lrat_verify_msg": lv_out,
        "upstream_lrat_check_ok": up_ok,
        "upstream_lrat_check_sec": round(up_sec, 2),
        "upstream_lrat_check_msg": up_summary,
        "dual_verified": dual_ok,
        "cake_lpr_path": str(cake_bin) if cake_bin else None,
        "cake_lpr_ok": cake_ok,
        "cake_lpr_sec": cake_sec,
        "cake_lpr_msg": cake_msg,
        "triple_verified": triple_ok,
        "all_passed": dual_ok and (cake_ok is not False),
    }


def main() -> int:
    ap = argparse.ArgumentParser(
        description="FIFO-streaming clean-CNF + dual/triple LRAT + k_ub positive-control certifier for v8 keys"
    )
    ap.add_argument("keys_json", type=Path)
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--lrat-timeout", type=int, default=21600)
    ap.add_argument("--min-free-gib", type=float, default=8.0)
    ap.add_argument("--eager-height", action="store_true")
    ap.add_argument("--no-static-tr", action="store_true")
    ap.add_argument("--sol", type=Path, default=None)
    args = ap.parse_args()

    v8_file = Path(v8.__file__).resolve()
    v8_sha = v8.sha256_file(v8_file)
    assert v8_sha == EXPECTED_V8_SHA256, f"Frozen v8_ghost_rankl.py SHA-256 mismatch: {v8_sha}"

    args.out_dir.mkdir(parents=True, exist_ok=True)
    free_gib = shutil.disk_usage(args.out_dir).free / (1024 ** 3)
    if free_gib < args.min_free_gib:
        raise RuntimeError(
            f"Refusing launch: free disk {free_gib:.2f} GiB < --min-free-gib {args.min_free_gib:.2f} GiB"
        )

    t0 = time.time()
    kd = json.loads(args.keys_json.read_text())
    iid = str(kd["iid"])
    k = int(kd["k"])
    rmax = int(kd["rmax"])

    dat = v8.DATA_DIR / f"data{iid}.dat"
    stacks = v8.load_caserta(dat)
    H = max(map(len, stacks)) + 2
    lb1 = v8.compute_lb1(stacks)
    is_sound_rmax = rmax >= lb1 + k
    assert is_sound_rmax, f"Refusing to certify unsound rmax={rmax} < lb1+k={lb1+k}"

    work_tmp = args.out_dir / f"tmp_fifo_{iid}_k{k}"
    if work_tmp.exists():
        shutil.rmtree(work_tmp)
    work_tmp.mkdir(parents=True, exist_ok=True)

    try:
        cnf_reg, meta_reg = v8.encode_v8(stacks, H, k)
        ctx_reg = v8.V8Ctx(cnf_reg, meta_reg, stacks, rmax=rmax)
        if args.eager_height:
            ctx_reg.add_height_all(H)
        if not args.no_static_tr:
            ctx_reg.add_static_tr()

        for tup in kd.get("pairs", []):
            ctx_reg.add_pair(int(tup[0]), str(tup[1]), int(tup[2]), str(tup[3]), int(tup[4]))
        for tup in kd.get("heights", []):
            ctx_reg.add_height_boundary(H, int(tup[0]), int(tup[1]))
        for tup in kd.get("rank_arcs", []):
            ctx_reg.add_rank_arc(str(tup[0]), tuple(tup[1]), tuple(tup[2]))
        for tup in kd.get("lifo_cuts", []):
            ctx_reg.add_exact_lifo_cut(int(tup[0]), str(tup[1]), int(tup[2]), str(tup[3]), int(tup[4]))

        cnf_p = work_tmp / f"v8_{iid}_k{k}.cnf"
        lrat_gz = args.out_dir / f"v8_{iid}_k{k}.lrat.gz"
        v8.write_dimacs(cnf_reg, cnf_p)
        cnf_sha = v8.sha256_file(cnf_p)

        print(
            f"[certify-fifo {iid} k={k} <= {lb1+k}] vars={cnf_reg.nvars} cl={len(cnf_reg.clauses)} "
            f"cnf_sha256={cnf_sha} free_gib={free_gib:.2f} lrat_timeout={args.lrat_timeout}s",
            flush=True,
        )

        lrat_res = certify_unsat_lrat_fifo(cnf_p, lrat_gz, work_tmp, timeout_sec=args.lrat_timeout)
        lrat_res["cnf_sha256"] = cnf_sha
        lrat_res["cnf_regenerated_clean"] = True

        sol_path = args.sol if args.sol is not None else v8.default_sol_for(iid)
        pos_ctrl = None
        if sol_path is not None and sol_path.exists():
            _, pm_greedy, ub = v8.parse_sol(stacks, H, sol_path)
            k_ub = ub - lb1
            cnf_pc, meta_pc = v8.encode_v8(stacks, H, k_ub)
            ctx_pc = v8.V8Ctx(cnf_pc, meta_pc, stacks, rmax=lb1 + k_ub)
            if args.eager_height:
                ctx_pc.add_height_all(H)
            if not args.no_static_tr:
                ctx_pc.add_static_tr()
            for tup in kd.get("pairs", []):
                ctx_pc.add_pair(int(tup[0]), str(tup[1]), int(tup[2]), str(tup[3]), int(tup[4]))
            for tup in kd.get("heights", []):
                ctx_pc.add_height_boundary(H, int(tup[0]), int(tup[1]))
            for tup in kd.get("rank_arcs", []):
                ctx_pc.add_rank_arc(str(tup[0]), tuple(tup[1]), tuple(tup[2]))
            for tup in kd.get("lifo_cuts", []):
                ctx_pc.add_exact_lifo_cut(int(tup[0]), str(tup[1]), int(tup[2]), str(tup[3]), int(tup[4]))
            rep = v8.fix_plan_v8(ctx_pc, pm_greedy, pin_ranks=True)
            pc_p = work_tmp / f"v8_posctl_{iid}_kub{k_ub}.cnf"
            v8.write_dimacs(cnf_pc, pc_p)
            pc_st, pc_sec = v8.solve_cnf_status(pc_p, timeout=600) if rep else ("NOT_REPRESENTABLE", 0.0)
            pc_ok = bool(rep and pc_st == "SAT")
            pos_ctrl = {
                "ub": ub,
                "k_ub": k_ub,
                "sol_file": str(sol_path),
                "representable": rep,
                "status": pc_st,
                "sec": round(pc_sec, 3),
                "ok": pc_ok,
            }
            pc_p.unlink(missing_ok=True)
            if not pc_ok:
                raise RuntimeError(f"HARD KILL: positive control FAILED on {iid} k_ub={k_ub}: {pos_ctrl}")

        cnf_gz = args.out_dir / f"v8_{iid}_k{k}.cnf.gz"
        with cnf_p.open("rb") as fi, gzip.open(cnf_gz, "wb", compresslevel=6) as fo:
            shutil.copyfileobj(fi, fo, length=1 << 20)
        cnf_gz_sha = v8.sha256_file(cnf_gz)
        cnf_p.unlink(missing_ok=True)

        keys_out = args.out_dir / f"keys_v8_{iid}_k{k}.json"
        if keys_out.resolve() != args.keys_json.resolve():
            shutil.copy2(args.keys_json, keys_out)

        result = {
            "schema": "v8_ghost_rankl_certified_fifo_result_v1",
            "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "v8_ghost_rankl_sha256": v8_sha,
            "iid": iid,
            "S": len(stacks),
            "N": sum(len(s) for s in stacks),
            "H": H,
            "lb1": lb1,
            "k": k,
            "ub_tested": lb1 + k,
            "rmax": rmax,
            "sound_rmax": is_sound_rmax,
            "status": "UNSAT" if lrat_res.get("all_passed") else "CERT_FAILED",
            "cert_wall_sec": round(time.time() - t0, 2),
            "vars": cnf_reg.nvars,
            "clauses": len(cnf_reg.clauses),
            "counts": {
                "pair_families": len(kd.get("pairs", [])),
                "height_boundaries": len(kd.get("heights", [])),
                "rank_arcs": len(kd.get("rank_arcs", [])),
                "lifo_cuts": len(kd.get("lifo_cuts", [])),
            },
            "lrat": lrat_res,
            "pos_ctrl_k_ub": pos_ctrl,
            "artifacts": {
                "cnf_gz": cnf_gz.name,
                "cnf_gz_sha256": cnf_gz_sha,
                "lrat_gz": lrat_gz.name if lrat_gz.exists() else None,
                "lrat_gz_sha256": lrat_res.get("lrat_gz_sha256"),
                "keys_json": keys_out.name,
            },
        }
        res_p = args.out_dir / f"result_v8_{iid}_k{k}.json"
        res_p.write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result, indent=2), flush=True)
        return 0 if lrat_res.get("all_passed") else 1
    finally:
        shutil.rmtree(work_tmp, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
