# Certified Exact Solutions and CakeML-Verified SAT/LRAT Lower Bounds for Caserta 10-6 Unrestricted Block Relocation Problem (H+2)

**Publisher:** Ainders (`https://www.ainders.dk`)  
**Research Lead:** Anders Houlberg  
**AI Research Team:** Joan (Claude Fable 5.2 / Opus 5.5), Astra (GPT-6.2-Astra), Anton & Gemini (Gemini 4 Neon)  
**Release Version:** `v1.0.0` (2026-12-14)  
**License:** MIT

## 1. Scientific Summary & Scope

This release provides self-contained software, clean-room verified upper-bound relocation plans, Lean 4 soundness formalization, independent 3-model audit reports (Astra 6.2 & Fable 5.2), and byte-identical SAT/LRAT CNF regeneration keys for the **40-instance Caserta `10-6` benchmark** of the **Unrestricted Block Relocation Problem (U-BRP)** under the standard `H = h_0 + 2` height cap (`S = 6` stacks, `N = 60` blocks, initial height `h_0 = 10`, maximum stack height `H = 12`).

All lower-bound proofs in this release are generated strictly from the single frozen `v8` stack (scoped to `S >= 2` stacks):
- `src/v8_ghost_rankl.py` — SHA-256: `b9ac0e70fa339108f3113288d4d31d6a867c28560cfd4918ccc72eeebdcbf0f1`
- `src/ubrp_bk_v5_rungs.py` — SHA-256: `95c245134583a07fd6aebb955e4f6891082633d3745b8bcf9ee96447d7ef1b24`
- `src/ubrp_bold_rungs.py` — SHA-256: `11f0a4253d44dfd4cb6989680f7c6a6820b2c3298004fe0f91617598280d1b50`
- `lean/UbrpV8Soundness.lean` — SHA-256: `42a3ef52032b25c700f08d7408d2c68c175ecbdb964b230cef2c804aa254e21f` (`Init`-only, `0 sorry`)

### Headline Verified Results (Frozen `v8` Only)
- **Exact `v8` closures (`LB == UB`):** **12/40** Caserta `10-6` H+2 instances (`10-6-2, 10-6-8, 10-6-11, 10-6-12, 10-6-14, 10-6-15, 10-6-16, 10-6-28, 10-6-29, 10-6-30, 10-6-31, 10-6-33`) — all **12/12** independently verified by `cake_lpr` and independent plan replay ([Fable 5.2 replay log](audits/FABLE_5_2_CAKE_LPR_REPLAYS_26.md)).
- **Additional certified `v8` lower-bound lifts on open instances:** **14/40** (`10-6-1, 10-6-4, 10-6-5, 10-6-6, 10-6-13, 10-6-18, 10-6-20, 10-6-24, 10-6-25, 10-6-27, 10-6-32, 10-6-36, 10-6-38, 10-6-40`), bringing total certified `v8` proofs to **26/40** — all **26/26** independently verified by `cake_lpr` (`s VERIFIED UNSAT`), `lrat_verify`, `drat-trim/lrat-check`, and incumbent positive controls (`pos_ctrl_k_ub`).
- **Clean-room verified upper-bound plans:** **40/40** valid U-BRP (`H=12`) plans with mean **64.075** relocations (independently verified by both Studio and Fable 5.2 simulators against raw Caserta `.dat` files, with negative controls).
- **Byte-identical CNF regeneration:** **26/26** staged `proof_keys/keys_v8_*.json` regenerate the exact certified DIMACS CNF SHA-256 byte-for-byte (verified inside an isolated sandbox with no external lab-directory access).
- **Semantic key validation (closing Astra 6.2's importer finding):** All **83,181** serialized key entries across all 26 proof-key files (`13,409` pairs, `1,493` heights, `45,367` rank_arcs, `22,912` lifo_cuts) pass strict semantic validation (`sx == sy`, endpoint roles, depth/label ordering) with **0 malformed entries**; Fable 5.2 additionally stress-tested the validator across **1,702 random small bays** (`568,713` accepted rank keys, **0 false UNSAT**).

## 2. Tool Versions, Data Provenance & Proof Archive Availability

- **Benchmark instance source (`data/caserta_10_6/data10-6-*.dat`):** Standard Caserta `10-6` (`CRPTestcases_Caserta`) benchmark from Caserta, Schwarze & Voß (2012), *"A mathematical formulation and complexity analysis of the blocks relocation problem"*, *European Journal of Operational Research* 219(1): 96–104 (University of Hamburg IWI benchmark archive: `https://www.bwl.uni-hamburg.de/en/iwi/forschung/projekte.html`).
- **SAT solver:** CaDiCaL `3.1.0` (`--lrat --no-binary`).
- **Verified LRAT proof checker:** CakeML `cake_lpr` (binary SHA-256 `0ddc61906dc34b5b1e29acef7fe8905bbc9a5c318f2a236b2524978e401d383f`; independently built and executed on all 26/26 proofs by Fable 5.2), alongside standalone C `lrat_verify` and upstream `drat-trim/lrat-check`.
- **Verification runtime:** Python `3.14.3` (`3.12+` compatible, standard library only — zero third-party packages required for `./verify_all.sh`).
- **Lean formalization:** `leanprover/lean4:v4.33.1` (`lean/UbrpV8Soundness.lean`, `import Init` only, `0 sorry`).
- **Compressed LRAT proof archive (`18.2 GiB` total `.lrat.gz`):** The 26 compressed `.lrat.gz` proof files (**18.2 GiB** total) are **not bundled inside this ~530 KB software and key package** due to file size. Exact raw LRAT and compressed `.lrat.gz` SHA-256 digests for all 26 proofs are recorded in `results/caserta_10_6_master_ledger.json` and `audits/FABLE_5_2_CAKE_LPR_REPLAYS_26.md`. The full 18.2 GiB `.lrat.gz` archive is retained in Ainders' external proof archive (available upon request or as a companion Zenodo dataset), and any researcher can deterministically regenerate every exact DIMACS CNF locally from `proof_keys/` and re-prove UNSAT with CaDiCaL `3.1.0` + `cake_lpr`.

## 3. Prior-Art Comparison & Strict Sobriety Caveats

- **Tanaka & Mizuno (2018), *Computers & Operations Research*, Table 3 (`10-6`, `H+2`, unrestricted):** reports **0/40** instances solved to optimality within a 1,800 s time limit.
- **Local `ucrp_idbb` reference control (`results/macbook_jt23_ucrp_idbb_control_2026-12-14.json`):** ran on MacBook M5 Max with **0/11** closed at 1,800 s and **0/20** closed at 3,600 s; earlier 600 s IDBB lower bounds averaged **53.300** relocations across the 40 bays (0/40 closed).
- **Jin & Tanaka (2023) (EJOR) caveat:** The full per-instance table of Jin & Tanaka (2023) remained paywalled at release time; accordingly, we make **no claim of beating Jin & Tanaka (2023)** per-instance optima or timing tables. Claims are strictly scoped to the verified mathematical optimality certificates (`LB == UB` under `H=12` U-BRP) and verified comparisons against Tanaka & Mizuno (2018) Table 3 and our local `ucrp_idbb` baseline.
- **Excluded comparator:** `arXiv:2504.09046` was withdrawn by its authors and is explicitly excluded.
- **Pre-v8 / experimental `v8.1` exclusion:** Earlier `v7` lower-bound runs and experimental `v8.1` candidate UNSAT runs are **excluded** from certified lower-bound claims. Only self-certifying `REAL_PLAN` upper-bound witnesses are included in `plans/`, as physical plans verify directly against raw `.dat` files independent of the generator.
- **Mandatory Astra 6.2 scope caveats:** The general encoder claim is scoped strictly to **`S >= 2` stacks** (single-stack `S=1` fails in `ubrp_bk_v5_rungs.py` `exactly_one([])`). Ghost variables (`z[x]`) remain unpinned in every certified CNF so blocks moved 4+ times retain legal witness assignments. `lean/UbrpV8Soundness.lean` proves selected semantic lemmas (`0 sorry`, `Init`-only), while Python-to-DIMACS correspondence was audited manually by Astra 6.2 ([full audit](audits/ASTRA_6_2_SOUNDNESS_AUDIT.md)). Because the frozen importer trusts serialized `rank_arcs` keys, soundness requires semantic key validation, which `./verify_all.sh` enforces on all 26 key files.

## 4. Independent 3-Model Verification Gate (All Passed)

- **Gemini 4 Neon (Studio & MacBook):** Proof generation, dual/triple LRAT certification, zero-raw-disk FIFO streaming, 26/26 byte-identical CNF regeneration, 83,181/83,181 semantic key validation, and 40/40 clean-room UB plan verification.
- **Astra (GPT-6.2-Astra):** **PASS WITH SCOPE CAVEATS** — Lean 4 soundness model (`lean/UbrpV8Soundness.lean`, `0 sorry`) + full line-by-line Python CNF generator audit ([`audits/ASTRA_6_2_SOUNDNESS_AUDIT.md`](audits/ASTRA_6_2_SOUNDNESS_AUDIT.md)). All scope caveats (builder digest, semantic key validation, `S >= 2` scope, Lean vs. manual audit wording, explicit `eager_height`/`static_tr` flags) are satisfied and enforced in `./verify_all.sh`.
- **Joan Review Team (Claude Fable 5.2):** **GO FOR v1.0.0** — Independent `cake_lpr` replays of **26/26** `v8` proofs (12/12 exact closures + 14/14 LB lifts), sandboxed `--all-cnf` 26/26 pass, independent 40/40 plan replays, 4,484-bay differential test (`0` false UNSAT), and 1,702-bay / 568,713-key validator stress test ([`audits/FABLE_5_2_CAKE_LPR_REPLAYS_26.md`](audits/FABLE_5_2_CAKE_LPR_REPLAYS_26.md)).

## 5. Complete 40-Instance Caserta `10-6` (`H+2`) Ledger

| Instance | IDBB 600s LB | `v8` Certified LB | Verified UB | Gap | Status | Host | Mode | `v8` CNF SHA-256 (12) | LRAT SHA-256 (12) | Fable `cake_lpr` |
|---|---:|---:|---:|---:|---|---|---|---|---|---|
| `10-6-1` | 53 | 65 | 68 | 3 | LB lifted | studio | lazy | `fe84ca3454e7` | `5364833fc2f3` | VERIFIED |
| `10-6-2` | 51 | 58 | 58 | 0 | **EXACT CLOSED** | studio | lazy | `5dff5d72212f` | `96d06c372b66` | VERIFIED |
| `10-6-3` | 51 | — | 67 | — | UB only | — | — | `—` | `—` | — |
| `10-6-4` | 57 | 67 | 69 | 2 | LB lifted | macbook | lazy | `27c87ad0deec` | `63c53c894704` | VERIFIED |
| `10-6-5` | 54 | 62 | 64 | 2 | LB lifted | studio | lazy | `965804e5c617` | `a4c91eeb543f` | VERIFIED |
| `10-6-6` | 54 | 65 | 67 | 2 | LB lifted | macbook | lazy | `6f697f998fc1` | `99fdf2430e47` | VERIFIED |
| `10-6-7` | 55 | — | 69 | — | UB only | — | — | `—` | `—` | — |
| `10-6-8` | 56 | 67 | 67 | 0 | **EXACT CLOSED** | macbook | lazy | `3ea40a348c0f` | `8504108fb1d9` | VERIFIED |
| `10-6-9` | 61 | — | 74 | — | UB only | — | — | `—` | `—` | — |
| `10-6-10` | 56 | — | 70 | — | UB only | — | — | `—` | `—` | — |
| `10-6-11` | 47 | 54 | 54 | 0 | **EXACT CLOSED** | studio | eager | `b51acf64b88d` | `eac7da5be2cd` | VERIFIED |
| `10-6-12` | 51 | 61 | 61 | 0 | **EXACT CLOSED** | macbook | lazy | `323c6bd0a3ed` | `2ec31a60c622` | VERIFIED |
| `10-6-13` | 55 | 62 | 66 | 4 | LB lifted | studio | lazy | `da0f42961608` | `165c47c32b0c` | VERIFIED |
| `10-6-14` | 52 | 65 | 65 | 0 | **EXACT CLOSED** | macbook | lazy | `48fd4a9f80a8` | `c907f83415b6` | VERIFIED |
| `10-6-15` | 48 | 58 | 58 | 0 | **EXACT CLOSED** | macbook | lazy | `e04b48e9dbf7` | `2a0d246b824e` | VERIFIED |
| `10-6-16` | 51 | 58 | 58 | 0 | **EXACT CLOSED** | studio | lazy | `a901414a680c` | `da75e3098ab9` | VERIFIED |
| `10-6-17` | 52 | — | 59 | — | UB only | — | — | `—` | `—` | — |
| `10-6-18` | 49 | 58 | 59 | 1 | LB lifted | studio | lazy | `50a27cb53f36` | `7aabf5e6c963` | VERIFIED |
| `10-6-19` | 51 | — | 61 | — | UB only | — | — | `—` | `—` | — |
| `10-6-20` | 58 | 69 | 70 | 1 | LB lifted | macbook | lazy | `edb57a4faae7` | `dc2cbacca5d1` | VERIFIED |
| `10-6-21` | 55 | — | 61 | — | UB only | — | — | `—` | `—` | — |
| `10-6-22` | 50 | — | 59 | — | UB only | — | — | `—` | `—` | — |
| `10-6-23` | 49 | — | 52 | — | UB only | — | — | `—` | `—` | — |
| `10-6-24` | 55 | 65 | 67 | 2 | LB lifted | studio | lazy | `ef1f2cf74efb` | `2eced69d1401` | VERIFIED |
| `10-6-25` | 56 | 66 | 68 | 2 | LB lifted | studio | lazy | `685c6b50afab` | `a6774352677e` | VERIFIED |
| `10-6-26` | 51 | — | 61 | — | UB only | — | — | `—` | `—` | — |
| `10-6-27` | 57 | 66 | 69 | 3 | LB lifted | studio | lazy | `b3b59ece559d` | `02f6b2b0c9ca` | VERIFIED |
| `10-6-28` | 53 | 62 | 62 | 0 | **EXACT CLOSED** | studio | lazy | `83c96a0f011a` | `183c0ee001bb` | VERIFIED |
| `10-6-29` | 53 | 62 | 62 | 0 | **EXACT CLOSED** | macbook | lazy | `7826818268b4` | `e2632ee04a2e` | VERIFIED |
| `10-6-30` | 52 | 62 | 62 | 0 | **EXACT CLOSED** | studio | lazy | `b3e4377c811b` | `ba3c09fb5bfa` | VERIFIED |
| `10-6-31` | 53 | 66 | 66 | 0 | **EXACT CLOSED** | macbook | lazy | `b2f6b7811179` | `aa7e13cd0fe4` | VERIFIED |
| `10-6-32` | 54 | 64 | 66 | 2 | LB lifted | macbook | lazy | `153c3263fe1a` | `9fde10417661` | VERIFIED |
| `10-6-33` | 54 | 65 | 65 | 0 | **EXACT CLOSED** | macbook | lazy | `61688006a457` | `21e9f10bebc3` | VERIFIED |
| `10-6-34` | 58 | — | 79 | — | UB only | — | — | `—` | `—` | — |
| `10-6-35` | 57 | — | 71 | — | UB only | — | — | `—` | `—` | — |
| `10-6-36` | 59 | 70 | 73 | 3 | LB lifted | studio | lazy | `3fc355603fdf` | `65338cb14167` | VERIFIED |
| `10-6-37` | 48 | — | 53 | — | UB only | — | — | `—` | `—` | — |
| `10-6-38` | 53 | 63 | 65 | 2 | LB lifted | macbook | lazy | `79d0653327c2` | `b0f35994409b` | VERIFIED |
| `10-6-39` | 49 | — | 54 | — | UB only | — | — | `—` | `—` | — |
| `10-6-40` | 54 | 63 | 64 | 1 | LB lifted | studio | lazy | `693da7b00622` | `a06829d023ae` | VERIFIED |

## 6. Quick Verification & Reproduction

```bash
# Check package integrity (must be 100% OK before and after verification)
shasum -a 256 -c SHA256SUMS.txt

# Quick check (~20s): frozen hashes + 83,181 key validations + 40/40 UB plans + negative controls + 3 CNF regenerations
./verify_all.sh

# Full check (~3.5 min): byte-identical CNF regeneration for all 26 certified v8 proofs
./verify_all.sh --all-cnf
```

*Hash-continuity note:* The frozen audited source files (`src/v8_ghost_rankl.py`, `src/ubrp_bk_v5_rungs.py`, `src/ubrp_bk_phase_rungs.py`, `src/ubrp_bold_rungs.py`, and `lean/UbrpV8Soundness.lean`) are preserved byte-identical to their audited SHA-256 digests and therefore retain legacy default path constants/comments that are overridden at runtime by `scripts/verify_release.py`.
