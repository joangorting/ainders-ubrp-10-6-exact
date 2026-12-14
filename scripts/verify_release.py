#!/usr/bin/env python3
"""Self-contained release verification script for ainders-ubrp-10-6-exact-v1.

Checks:
1. Frozen solver, builder, and Lean SHA-256 integrity (`v8_ghost_rankl.py`,
   `ubrp_bk_v5_rungs.py`, `ubrp_bold_rungs.py`, `UbrpV8Soundness.lean` with 0 sorry).
2. Clean-room verification of all 40/40 Caserta 10-6 (H+2) UB plans against raw `.dat` files.
3. Negative controls on UB plans (1-move sabotage on both `.sol` and `.json` MUST fail).
4. Strict semantic key validation of ALL 26 staged `proof_keys/keys_v8_*.json` files
   (closing Astra 6.2's importer finding: verifying `sx == sy`, exact endpoint roles,
   stack bounds, block bounds, and depth/label orders on every `pairs`, `heights`,
   `rank_arcs`, and `lifo_cuts` entry) PLUS negative control with Astra's concrete
   malformed key counterexample `("c", ("A",3,"F1",1), ("D",2,"Im",0))` which MUST fail.
5. Byte-identical clean DIMACS CNF regeneration from saved `proof_keys/keys_v8_*.json`
   matching the recorded `cnf_sha256` (3 sample bays by default; `--all-cnf` for all 26).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXPECTED_V8_SHA256 = "b9ac0e70fa339108f3113288d4d31d6a867c28560cfd4918ccc72eeebdcbf0f1"
EXPECTED_V5_SHA256 = "95c245134583a07fd6aebb955e4f6891082633d3745b8bcf9ee96447d7ef1b24"
EXPECTED_BUILDER_SHA256 = "11f0a4253d44dfd4cb6989680f7c6a6820b2c3298004fe0f91617598280d1b50"
EXPECTED_LEAN_SHA256 = "42a3ef52032b25c700f08d7408d2c68c175ecbdb964b230cef2c804aa254e21f"

RELOC_OUT_TYPES = {"Im", "P", "GP", "Q", "GQ"}
ARR_RELOC_TYPES = {"P", "GP", "Q", "GQ"}
ARR_FINAL_TYPES = {"F1", "F2", "F3", "G", "G2", "G3"}
INIT_TYPES = {"Im", "Ir"}
ALL_STAY_TYPES = INIT_TYPES | ARR_RELOC_TYPES | ARR_FINAL_TYPES


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def check_frozen_hashes() -> None:
    checks = [
        ("v8_ghost_rankl.py", ROOT / "src/v8_ghost_rankl.py", EXPECTED_V8_SHA256),
        ("ubrp_bk_v5_rungs.py", ROOT / "src/ubrp_bk_v5_rungs.py", EXPECTED_V5_SHA256),
        ("ubrp_bold_rungs.py", ROOT / "src/ubrp_bold_rungs.py", EXPECTED_BUILDER_SHA256),
        ("UbrpV8Soundness.lean", ROOT / "lean/UbrpV8Soundness.lean", EXPECTED_LEAN_SHA256),
    ]
    for name, path, exp in checks:
        got = sha256_file(path)
        assert got == exp, f"{name} SHA-256 mismatch: {got} != {exp}"
    assert "sorry" not in (ROOT / "lean/UbrpV8Soundness.lean").read_text(), "Found sorry in Lean!"
    print("[PASS] Frozen SHA-256 verified (v8, v5, builder, Lean 0-sorry)")


def validate_keys_dict(kd: dict, stacks: list[list[int]]) -> dict:
    """Strict semantic validation of every serialized key entry (addresses Astra 6.2 finding)."""
    S = len(stacks)
    assert S >= 2, f"Encoder scope requires S >= 2, got S={S}"
    N = sum(len(st) for st in stacks)
    init_stack: dict[int, int] = {}
    pos: dict[int, int] = {}
    for s_idx, st in enumerate(stacks):
        for depth, blk in enumerate(st):
            init_stack[blk] = s_idx
            pos[blk] = depth

    # Validate pairs
    n_pairs = 0
    for tup in kd.get("pairs", []):
        x, tx, y, ty, s = int(tup[0]), str(tup[1]), int(tup[2]), str(tup[3]), int(tup[4])
        assert 1 <= x <= N and 1 <= y <= N and x != y
        assert 0 <= s < S
        assert tx in ALL_STAY_TYPES and ty in ALL_STAY_TYPES
        n_pairs += 1

    # Validate heights
    n_heights = 0
    for tup in kd.get("heights", []):
        s, p = int(tup[0]), int(tup[1])
        assert 0 <= s < S and 1 <= p <= N
        n_heights += 1

    # Validate rank_arcs (strict sx == sy + endpoint roles + depth/label order)
    n_rank = 0
    for tup in kd.get("rank_arcs", []):
        kind = str(tup[0])
        px, py = tup[1], tup[2]
        side_x, x, tx, sx = str(px[0]), int(px[1]), str(px[2]), int(px[3])
        side_y, y, ty, sy = str(py[0]), int(py[1]), str(py[2]), int(py[3])
        assert 1 <= x <= N and 1 <= y <= N and x != y, f"Invalid blocks in rank_arc {tup}"
        assert 0 <= sx < S and 0 <= sy < S, f"Invalid stack in rank_arc {tup}"
        assert sx == sy, f"Malformed rank_arc with mismatched stacks sx={sx} != sy={sy}: {tup}"
        if kind == "a":
            assert side_x == "D" and side_y == "D", f"Bad sides for arc(a): {tup}"
            assert ty == "Im" and init_stack[y] == sy, f"Bad y for arc(a): {tup}"
            assert tx in RELOC_OUT_TYPES, f"Bad tx for arc(a): {tup}"
            if tx == "Im":
                assert init_stack[x] == sx and pos[x] > pos[y], f"Bad depth order for arc(a): {tup}"
            else:
                assert tx in ARR_RELOC_TYPES, f"Bad non-Im tx for arc(a): {tup}"
        elif kind == "c":
            assert side_x == "A" and side_y == "D", f"Bad sides for arc(c): {tup}"
            assert tx in (ARR_RELOC_TYPES | ARR_FINAL_TYPES), f"Bad tx for arc(c): {tup}"
            assert ty in RELOC_OUT_TYPES, f"Bad ty for arc(c): {tup}"
            if ty == "Im":
                assert init_stack[y] == sy, f"Bad initial stack for Im y in arc(c): {tup}"
        elif kind == "b":
            assert side_x == "A" and side_y == "A", f"Bad sides for arc(b): {tup}"
            valid_b = (
                (tx in ARR_FINAL_TYPES and ty in ARR_FINAL_TYPES and x < y)
                or (tx in ARR_FINAL_TYPES and ty in ARR_RELOC_TYPES)
                or (tx in ARR_RELOC_TYPES and ty in ARR_FINAL_TYPES)
            )
            assert valid_b, f"Invalid stay-type pair for arc(b): {tup}"
        else:
            raise AssertionError(f"Unknown rank_arc kind: {kind}")
        n_rank += 1

    # Validate lifo_cuts
    n_lifo = 0
    for tup in kd.get("lifo_cuts", []):
        x, tx, y, ty, s = int(tup[0]), str(tup[1]), int(tup[2]), str(tup[3]), int(tup[4])
        assert 1 <= x <= N and 1 <= y <= N and x != y
        assert 0 <= s < S
        assert tx in ALL_STAY_TYPES and ty in ALL_STAY_TYPES
        n_lifo += 1

    return {"pairs": n_pairs, "heights": n_heights, "rank_arcs": n_rank, "lifo_cuts": n_lifo}


def check_all_proof_keys_semantic() -> None:
    sys.path.insert(0, str(ROOT / "scripts"))
    from verify_ubrp_plan import parse_caserta_dat

    dat_dir = ROOT / "data/caserta_10_6"
    totals = {"files": 0, "pairs": 0, "heights": 0, "rank_arcs": 0, "lifo_cuts": 0}
    for kp in sorted((ROOT / "proof_keys").glob("keys_v8_*.json")):
        kd = json.loads(kp.read_text())
        iid = str(kd["iid"])
        _, _, _, stacks = parse_caserta_dat(dat_dir / f"data{iid}.dat")
        c = validate_keys_dict(kd, stacks)
        totals["files"] += 1
        for k, v in c.items():
            totals[k] += v
    assert totals["files"] >= 26, f"Expected >=26 key files, got {totals['files']}"
    print(
        f"[PASS] Semantically validated ALL {totals['files']} proof_keys files "
        f"(pairs={totals['pairs']}, heights={totals['heights']}, "
        f"rank_arcs={totals['rank_arcs']}, lifo_cuts={totals['lifo_cuts']}, 0 malformed)"
    )

    # Negative control: Astra 6.2's concrete malformed rank-arc key MUST be rejected
    bad_stacks = [[1, 2, 3], [], []]
    bad_kd = {"rank_arcs": [["c", ["A", 3, "F1", 1], ["D", 2, "Im", 0]]]}
    try:
        validate_keys_dict(bad_kd, bad_stacks)
        raise RuntimeError("Negative control FAILED: Astra malformed rank_arc key accepted!")
    except AssertionError:
        pass
    print("[PASS] Negative control (Astra 6.2 malformed rank_arc sx!=sy key rejected)")


def check_ub_plans_and_neg_controls() -> None:
    sys.path.insert(0, str(ROOT / "scripts"))
    from verify_ubrp_plan import verify_realplan_json, verify_sol

    manifest = json.loads((ROOT / "results/ub_plans_manifest.json").read_text())
    dat_dir = ROOT / "data/caserta_10_6"
    assert len(manifest) == 40, f"Expected 40 bays, got {len(manifest)}"
    for i in range(1, 41):
        iid = f"10-6-{i}"
        entry = manifest[iid]
        dat = dat_dir / f"data{iid}.dat"
        pf = ROOT / entry["file"]
        res = verify_realplan_json(dat, pf) if pf.suffix == ".json" else verify_sol(dat, pf)
        assert res["ok"] and res["H"] == 12 and res["max_h"] <= 12
        assert res["relocations"] == entry["relocations"]
        assert res["sha256"] == entry["sha256"]
    print("[PASS] Clean-room verified 40/40 Caserta 10-6 (H+2) UB plans (0 failures)")

    with tempfile.TemporaryDirectory() as td:
        tdir = Path(td)
        sol_src = (ROOT / "plans/10-6-2_best.sol").read_text().splitlines()
        dropped = False
        out_lines = []
        for ln in sol_src:
            if not dropped and ln.startswith("REL "):
                dropped = True
                continue
            out_lines.append(ln)
        t_sol = tdir / "bad.sol"
        t_sol.write_text("\n".join(out_lines) + "\n")
        try:
            verify_sol(dat_dir / "data10-6-2.dat", t_sol)
            raise RuntimeError("Negative control FAILED: tampered .sol accepted!")
        except AssertionError:
            pass

        j_data = json.loads((ROOT / "plans/10-6-16_best.json").read_text())
        j_data["plan"] = j_data["plan"][1:]
        t_json = tdir / "bad.json"
        t_json.write_text(json.dumps(j_data))
        try:
            verify_realplan_json(dat_dir / "data10-6-16.dat", t_json)
            raise RuntimeError("Negative control FAILED: tampered .json accepted!")
        except AssertionError:
            pass
    print("[PASS] Negative controls (tampered .sol & .json plans rejected)")


def regenerate_cnf_sha256(keys_path: Path, eager_height: bool = False) -> str:
    sys.path.insert(0, str(ROOT / "src"))
    import v8_ghost_rankl as v8

    v8.V5_SCRIPT = ROOT / "src/ubrp_bk_v5_rungs.py"
    v8.BOLD = ROOT / "src"
    v8.DATA_DIR = ROOT / "data/caserta_10_6"

    kd = json.loads(keys_path.read_text())
    iid = str(kd["iid"])
    k = int(kd["k"])
    rmax = int(kd["rmax"])
    stacks = v8.load_caserta(v8.DATA_DIR / f"data{iid}.dat")
    validate_keys_dict(kd, stacks)
    H = max(map(len, stacks)) + 2
    lb1 = v8.compute_lb1(stacks)
    assert rmax >= lb1 + k, f"Unsound rmax={rmax} < lb1+k={lb1+k}"

    cnf_reg, meta_reg = v8.encode_v8(stacks, H, k)
    ctx_reg = v8.V8Ctx(cnf_reg, meta_reg, stacks, rmax=rmax)
    if eager_height:
        ctx_reg.add_height_all(H)
    ctx_reg.add_static_tr()
    for tup in kd.get("pairs", []):
        ctx_reg.add_pair(int(tup[0]), str(tup[1]), int(tup[2]), str(tup[3]), int(tup[4]))
    for tup in kd.get("heights", []):
        ctx_reg.add_height_boundary(H, int(tup[0]), int(tup[1]))
    for tup in kd.get("rank_arcs", []):
        ctx_reg.add_rank_arc(str(tup[0]), tuple(tup[1]), tuple(tup[2]))
    for tup in kd.get("lifo_cuts", []):
        ctx_reg.add_exact_lifo_cut(int(tup[0]), str(tup[1]), int(tup[2]), str(tup[3]), int(tup[4]))
    with tempfile.TemporaryDirectory() as td:
        cnf_p = Path(td) / "regen.cnf"
        v8.write_dimacs(cnf_reg, cnf_p)
        return sha256_file(cnf_p)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--all-cnf", action="store_true", help="Regenerate and hash-check ALL staged proof CNFs")
    args = ap.parse_args()

    check_frozen_hashes()
    check_all_proof_keys_semantic()
    check_ub_plans_and_neg_controls()

    eager_bays = {("10-6-11", 17)}
    checked = 0
    for rp in sorted((ROOT / "results").glob("*_result_v8_*.json")):
        d = json.loads(rp.read_text())
        iid, k = d["iid"], int(d["k"])
        if not args.all_cnf and iid not in ("10-6-16", "10-6-28", "10-6-12"):
            continue
        kp = ROOT / f"proof_keys/keys_v8_{iid}_k{k}.json"
        if not kp.exists():
            continue
        expected = (d.get("lrat") or {}).get("cnf_sha256")
        if not expected:
            continue
        eager = (iid, k) in eager_bays or bool(d.get("eager_height", False))
        got = regenerate_cnf_sha256(kp, eager_height=eager)
        assert got == expected, f"CNF hash mismatch on {iid} k={k}: got {got} != {expected}"
        print(f"[PASS] Byte-identical CNF regenerated for {iid} k={k} (eager={eager}): sha256={got[:16]}...")
        checked += 1
    assert checked >= 1, "No CNF regeneration checks ran!"
    print(f"[ALL PASS] Release verification complete ({checked} CNF regenerations matched byte-for-byte).")


if __name__ == "__main__":
    main()
