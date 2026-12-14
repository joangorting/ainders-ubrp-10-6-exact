#!/usr/bin/env python3
"""Independent zero-dependency clean-room U-BRP (Caserta H+2) plan verifier.

Supports both:
- `.sol` format (`REL s_from s_to` / `RET s blk`)
- `v8_realplan_*.json` format (`plan`: list of `[phase_blk, moved_blk, s_from, s_to, tag]`)
"""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path


def parse_caserta_dat(dat_path: Path) -> tuple[int, int, int, list[list[int]]]:
    lines = [ln.strip() for ln in dat_path.read_text().splitlines() if ln.strip()]
    S, N = map(int, lines[0].split())
    stacks: list[list[int]] = []
    max_init_h = 0
    for ln in lines[1 : 1 + S]:
        nums = list(map(int, ln.split()))
        cnt = nums[0]
        blks = nums[1:]
        assert len(blks) == cnt, f"{dat_path}: expected {cnt} blocks, got {len(blks)}"
        max_init_h = max(max_init_h, cnt)
        stacks.append(blks)  # bottom -> top
    flat = [b for st in stacks for b in st]
    assert sorted(flat) == list(range(1, N + 1)), f"{dat_path}: blocks not 1..{N}"
    H = max_init_h + 2
    return S, N, H, stacks


def verify_sol(dat_path: Path, sol_path: Path) -> dict:
    S, N, H, stacks = parse_caserta_dat(dat_path)
    expected_next = 1
    relocs = 0
    max_h = max(len(st) for st in stacks)
    declared_relocs = None
    for raw in sol_path.read_text().splitlines():
        parts = raw.strip().split()
        if not parts:
            continue
        if parts[0] == "MODE":
            assert parts[1].lower() == "ubrp", f"Unexpected mode {parts[1]}"
        elif parts[0] == "RELOCATIONS":
            declared_relocs = int(parts[1])
        elif parts[0] == "REL":
            s_from, s_to = int(parts[1]), int(parts[2])
            assert 0 <= s_from < S and 0 <= s_to < S and s_from != s_to
            assert stacks[s_from], f"REL from empty stack {s_from}"
            assert len(stacks[s_to]) < H, f"REL overflow on stack {s_to} (H={H})"
            blk = stacks[s_from].pop()
            stacks[s_to].append(blk)
            relocs += 1
            max_h = max(max_h, len(stacks[s_to]))
        elif parts[0] == "RET":
            s, blk = int(parts[1]), int(parts[2])
            assert 0 <= s < S and stacks[s], f"RET from empty stack {s}"
            top = stacks[s].pop()
            assert top == blk == expected_next, f"RET mismatch: top={top}, arg={blk}, expected={expected_next}"
            expected_next += 1
        else:
            raise AssertionError(f"Unknown line: {raw}")
    assert expected_next == N + 1, f"Only retrieved {expected_next - 1}/{N}"
    assert all(len(st) == 0 for st in stacks), "Non-empty stacks left"
    if declared_relocs is not None:
        assert declared_relocs == relocs, f"Declared {declared_relocs} != actual {relocs}"
    return {
        "ok": True,
        "format": "sol",
        "S": S,
        "N": N,
        "H": H,
        "relocations": relocs,
        "max_h": max_h,
        "sha256": hashlib.sha256(sol_path.read_bytes()).hexdigest(),
    }


def verify_realplan_json(dat_path: Path, json_path: Path) -> dict:
    S, N, H, stacks = parse_caserta_dat(dat_path)
    data = json.loads(json_path.read_text())
    plan = data["plan"]
    by_phase: dict[int, list[tuple[int, int, int]]] = {}
    for entry in plan:
        ph, blk, s_from, s_to = int(entry[0]), int(entry[1]), int(entry[2]), int(entry[3])
        by_phase.setdefault(ph, []).append((blk, s_from, s_to))
    relocs = 0
    max_h = max(len(st) for st in stacks)
    for target in range(1, N + 1):
        for blk, s_from, s_to in by_phase.get(target, []):
            assert 0 <= s_from < S and 0 <= s_to < S and s_from != s_to
            assert stacks[s_from] and stacks[s_from][-1] == blk, (
                f"Phase {target}: expected top {blk} on stack {s_from}, got {stacks[s_from][-1] if stacks[s_from] else None}"
            )
            assert len(stacks[s_to]) < H, f"Phase {target}: overflow on stack {s_to} (H={H})"
            stacks[s_from].pop()
            stacks[s_to].append(blk)
            relocs += 1
            max_h = max(max_h, len(stacks[s_to]))
        # Retrieve target from whichever stack has it on top
        found = None
        for s in range(S):
            if stacks[s] and stacks[s][-1] == target:
                found = s
                break
        assert found is not None, f"Phase {target}: target block {target} not exposed on top of any stack"
        stacks[found].pop()
    assert all(len(st) == 0 for st in stacks), "Non-empty stacks left"
    assert relocs == int(data["relocations"]), f"Declared {data['relocations']} != actual {relocs}"
    return {
        "ok": True,
        "format": "v8_realplan_json",
        "S": S,
        "N": N,
        "H": H,
        "relocations": relocs,
        "max_h": max_h,
        "sha256": hashlib.sha256(json_path.read_bytes()).hexdigest(),
    }


if __name__ == "__main__":
    dat = Path(sys.argv[1])
    plan_file = Path(sys.argv[2])
    res = verify_realplan_json(dat, plan_file) if plan_file.suffix == ".json" else verify_sol(dat, plan_file)
    print(json.dumps(res))
