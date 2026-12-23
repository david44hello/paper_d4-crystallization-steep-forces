# Four-Dimensional Crystallization Holds for Steep Forces, Settling Cohn–Kumar–Schürmann's (2009) Low-Density Conjecture

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25323816](https://doi.org/10.5281/zenodo.25323816)).

The paper is about particles in four-dimensional space with a steep repulsive force, for example `r^(-s)` with large `s` or the Gaussian `e^{-π r²}` at low density. It proves that the root lattice `D₄`, scaled to density 1/8, has the lowest energy among all locally finite configurations of at least this density. For the Gaussian the same holds at every sufficiently low density. Up to rigid motions the lattice is the only periodic set of its density with the same energy, and a stationary simple point process of this intensity with the same energy is almost surely a rigid motion of the lattice. It also treats Riesz energies on the unit cube and on rectifiable sets, clusters with a Lennard–Jones force, and finite rearrangements of the lattice.

What is in this repository:

- `lean/`: the definitions, the theorems of the paper and their proofs, in Lean 4 with Mathlib.
- `LICENSE`, `NOTICE`: the terms of use, and the source of the files in `lean/D4Crystallization/LiCells/`.

The Lean proofs take one theorem of another author as a hypothesis. The README of the `lean` folder names it.

Start with the [README of the `lean` folder](lean/README.md).

Written with the help of AI.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
