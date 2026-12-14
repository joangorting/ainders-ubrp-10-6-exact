#!/usr/bin/env python3
"""Minimal CNFBuilder + compute_lb1 shim for running frozen ubrp_bk_v5_rungs.py on Studio."""
from __future__ import annotations
from pathlib import Path
from typing import Iterable, List, Sequence


class CNFBuilder:
    def __init__(self) -> None:
        self.num_vars = 0
        self.clauses: List[List[int]] = []

    def new_var(self) -> int:
        self.num_vars += 1
        return self.num_vars

    def add(self, *lits: int) -> None:
        self.clauses.append(list(lits))

    def exactly_one(self, lits: Sequence[int]) -> None:
        lits = list(lits)
        self.add(*lits)
        n = len(lits)
        if n <= 4:
            for i in range(n):
                for j in range(i + 1, n):
                    self.add(-lits[i], -lits[j])
        else:
            self.at_most_k(lits, 1)

    def at_most_k(self, lits: Sequence[int], k: int) -> None:
        lits = list(lits)
        n = len(lits)
        if k < 0:
            self.add()
            return
        if k == 0:
            for x in lits:
                self.add(-x)
            return
        if k >= n:
            return
        # Sinz sequential counter
        s = [[self.new_var() for _ in range(k)] for _ in range(n - 1)]
        self.add(-lits[0], s[0][0])
        for j in range(1, k):
            self.add(-s[0][j])
        for i in range(1, n - 1):
            self.add(-lits[i], s[i][0])
            self.add(-s[i - 1][0], s[i][0])
            for j in range(1, k):
                self.add(-lits[i], -s[i - 1][j - 1], s[i][j])
                self.add(-s[i - 1][j], s[i][j])
            self.add(-lits[i], -s[i - 1][k - 1])
        self.add(-lits[n - 1], -s[n - 2][k - 1])

    def write_dimacs(self, path: Path) -> None:
        with open(path, "w") as f:
            f.write(f"p cnf {self.num_vars} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")


def compute_lb1(stacks: Sequence[Sequence[int]]) -> int:
    bad = 0
    for st in stacks:
        if not st:
            continue
        cur_min = st[0]
        for b in st[1:]:
            if b > cur_min:
                bad += 1
            else:
                cur_min = b
    return bad
