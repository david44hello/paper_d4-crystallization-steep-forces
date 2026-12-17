# Four-Dimensional Crystallization Holds for Steep Forces, Settling Cohn–Kumar–Schürmann's (2009) Low-Density Conjecture

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Four-Dimensional Crystallization Holds for Steep Forces, Settling Cohn–Kumar–Schürmann's (2009) Low-Density Conjecture*.

## Summary

Cohn, Kumar, and Schürmann conjectured in 2009, from numerical evidence, that the root lattice `D_4` is a ground state of the Gaussian core model in `ℝ⁴` at every density; we prove this at low density. More generally, we prove that scaled `D_4` minimizes pair energy globally among all locally finite configurations in `ℝ⁴` of fixed (or greater) lower density for every sufficiently steep convex decreasing potential, including hypersingular Riesz potentials `r^(−s)` for large finite `s ≥ s_0`. Every minimizing periodic set at that density is isometric to scaled `D_4`, and every minimizing stationary point process of that intensity is supported almost surely on its rigid motions. Because the four-dimensional Cohn–Elkies linear programming bound has a strict gap even for hard spheres, we instead prove a finite-window coercive pressure inequality combining localized defect-interface bounds from the four-dimensional sphere packing theorem with equivariant `W(F_4)` root-path averaging; our proofs add no new computer assistance while inheriting the stated verification contracts of the four-dimensional sphere packing theorem. Consequences include `C_{s,4} = 2^(s/4) ζ_{D_4}(s)` with unit-cube deficit `−Θ_s(N^(−1/4))`, free-boundary four-dimensional Lennard–Jones crystallization with `N^(3/4)` surface scaling, and strict finite-rearrangement stability.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/d4_crystallization_steep_forces_v1.pdf` | Frozen `v1` manuscript PDF (30 pages) |
| `paper/d4_crystallization_steep_forces.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`D4Crystallization`, `26` unconditional `PROVED` + `5` conditional given weak `(1.10)` = `31` mapped declarations across `36` `.lean` files, `0` custom axioms, `0` cited assumptions) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`26` unconditional `PROVED` + `5` conditional given weak `(1.10)` = `31` mapped declarations, `0` custom axioms, `0` cited assumptions; Theorem 1.2 and results resting on its coercive term kept in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`, selected steps of the proofs that do not rest on the computer-assisted geometry of the four-dimensional sphere packing theorem: selected lattice facts about `H`, Lemmas 1.1, 2.1, 2.2, and 4.3, the upper bounds in (1.14) and (1.18), the equilibrium parameters (1.17), the four-dimensional Loomis–Whitney inequality, and the deductions of Theorem 1.3(1), of the lower bound in (1.14), and of the value of `C_{s,4}` from the weak form of (1.10). Theorem 1.2 (the coercive pressure inequality) and the results resting on its coercive term remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
