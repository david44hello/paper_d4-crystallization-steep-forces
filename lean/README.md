<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000142](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000142&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_d4-crystallization-steep-forces/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Four-Dimensional Crystallization Holds for Steep Forces

This folder proves the main theorems of the paper, given one theorem of another author that is named below: Theorems 1.2, 1.3, 1.4 and 1.5, Corollary 1.6 and Lemma 1.1. The paper's link is on the front page of this repository.

- **What is assumed.** One theorem of another author. It is a visible hypothesis and is not declared as an axiom:

  | Hypothesis | Source | Used by |
  |---|---|---|
  | `LiLocalCount` | K. Li, *The sphere packing problem in dimension 4*, preprint hexagon:2612.02146, version 2, Proposition 2.1: the weighted number of neighbors of a ball in a packing is at most 24, with equality only for the regular 24-cell | the seven main theorems |

  Li's public Lean library also proves it. That proof needs about 1,500 more files with 300 MB of text, so the proposition is a hypothesis here.
- **What is proved.** Every other step, with Lean's three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The inequalities for the cells of the sphere packing proof (Propositions 3.1, 4.1 and 5.1 of the same preprint) are not assumed. Their Lean proofs, by the same author, are in the folder `LiCells`.
- **The objects are the real ones.** The ground state property is proved against all locally finite sets, without any periodicity. Densities and energies are the lower and upper limits of the paper. A stationary point process is a random locally finite set whose law does not change under translations.
- **Not formalized:** the explicit value for the sphere `S⁴`, that smooth compact manifolds are rectifiable sets, the order 1152 of the symmetry group of the lattice, the formula for the numbers of vectors in all shells (the first twelve are proved), the sharper bound `n_l ≤ C l² log(l + 2)` for the shells, that a probability space in `Type` is enough for every stationary point process, and the discussion of the literature. The lemmas and propositions of Sections 2 to 5 are not all stated one by one. Where a proof takes another way, they are not needed.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` lists the results with their Lean theorems. The one file with open proofs is `RegistryChallenge.lean`. It states the main theorems for an independent check with `lake comparator`.

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and compares the axiom reports with `AUDIT.md`. It ends with `PASS Build, source scan and mapped declaration audit.` The comparator checks that the library proves exactly the statements of `RegistryChallenge.lean`. It ends with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`. The files in `D4Crystallization/LiCells/` come from another library with the same license; see `../NOTICE`.
