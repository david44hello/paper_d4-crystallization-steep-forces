# Lean 4 formalization: Four-Dimensional Crystallization Holds for Steep Forces

This folder proves the main theorems of the paper, given two theorems of other authors that are listed below: Theorems 1.2, 1.3, 1.4 and 1.5, Corollary 1.6 and Lemma 1.1. The paper's link is on the front page of this repository.

- **What is assumed.** Two theorems of other authors. They are visible hypotheses and are not declared as axioms:

  | Hypothesis | Source | Used by |
  |---|---|---|
  | `LiLocalCount` | K. Li, *The sphere packing problem in dimension 4*, preprint hexagon:2612.02146, version 2, Proposition 2.1: the weighted number of neighbors of a ball in a packing is at most 24, with equality only for the regular 24-cell | the seven main theorems |
  | `BorodachovHardinSaff` | S. V. Borodachov, D. P. Hardin and E. B. Saff, Trans. Amer. Math. Soc. 360 (2008), 1559–1580, Theorem 2 for dimension 4: for each `s > 4` the weighted Riesz energies on compact rectifiable sets have a limit with one constant for all sets and weights | Theorem 1.4 (2) only |

  Li's public Lean library also proves the first one. That proof needs about 1,500 more files with 300 MB of text, so the proposition is a hypothesis here.
- **What is proved.** Every other step, with Lean's three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The inequalities for the cells of the sphere packing proof (Propositions 3.1, 4.1 and 5.1 of the same preprint) are not assumed. Their Lean proofs, by the same author, are in the folder `LiCells`.
- **The objects are the real ones.** The ground state property is proved against all locally finite sets, without any periodicity. Densities and energies are the lower and upper limits of the paper. A stationary point process is a random locally finite set whose law does not change under translations.
- **Not formalized:** the explicit value for the sphere `S⁴`, that smooth compact manifolds are rectifiable sets, the order 1152 of the symmetry group of the lattice, the formula for the numbers of vectors in all shells (the first twelve are proved), the sharper bound `n_l ≤ C l² log(l + 2)` for the shells, and the discussion of the literature. The lemmas of Sections 2 to 5 are not all stated one by one. Where a proof takes another way, they are not needed.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` lists the results with their Lean theorems. The one file with open proofs is `RegistryChallenge.lean`. It states the main theorems for an independent check with `lake comparator`.

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and compares the axiom reports with `AUDIT.md`. It ends with `PASS Build, source scan and mapped declaration audit.` The comparator checks that the library proves exactly the statements of `RegistryChallenge.lean`. It ends with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`. The files in `D4Crystallization/LiCells/` come from another library with the same license; see `../NOTICE`.
