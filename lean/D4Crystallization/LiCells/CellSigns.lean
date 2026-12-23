-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FiveSiteSigns
public import D4Crystallization.LiCells.ScalarComparison
public import D4Crystallization.LiCells.FourSiteSigns

@[expose] public section

/-!
# Nonnegative full-cell scores

This is the cell theorem, `prop:cell` in the paper (section `sec:signs`),
and the entry point of the cell step.

`D4.Cell.cell_signs : FullSigns` says that `0 ≤ fullScore S` for every
finite set `S` of sites with all pairwise distances at least 2 such that
`legal S S` holds, that is, some point has the same distance `r < √2`
from every site. Such a set has at most five sites (`legal.card_le`).

The proof splits by size (`fullSignsOfFourFive`).
* At most three sites: explicit lower bounds (`lowerSigns` in
  `LowerSigns`, built on the `Lower*` modules).
* Four and five sites: the cell is cut into pyramids and the pyramids
  into flags. One scalar inequality for a single flag, `comparison`
  (`ScalarComparison`), then gives both signs (`signs_four` in
  `FourSiteSigns`, `signs_five` in `FiveSiteSigns`).

Modules of the four- and five-site argument, in proof order:
1. Scalar comparison for one flag. `FlagScalar` states it. The `Scalar*`
   modules integrate it from two one-variable bounds,
   `StretchComparison` (edge) and `ContactComparison` (contact), whose
   polynomial certificates are the `Poly*` modules.
2. One flag pair as a simplex. `FlagPair*`, `FlagSlices`, `FlagResize`
   and `Cone*` show that its score is its volume times the scalar score
   (`anglePair`).
3. A pyramid as a sum of flags. `Split*` and `PyramidFlags` give
   `pyramid_eq`.
4. Averaging over the flags of a base. `FlagChain` and `Average*` give
   `nested_bound`.
5. Four sites. `FourSiteBound`, `RegularFlag` (the regular contact
   tetrahedron), `FourSiteSigns`.
6. Five sites. `Fan*` split the cell at its center into pyramids, and
   `FiveSiteBound` and `FiveSiteSigns` conclude.

Paper labels: step 1 is `signs:comparison`, proved in `cells:comparison`;
step 2 is `signs:flag` and `cells:flag`; step 3 is `signs:pyramid`; step 4
is `signs:averages`; steps 5 and 6 are `signs:proof`, with the contact
case in `cells:contact`. The lower cells are `signs:low` and `cells:lower`.

Equality information. The later steps use only `FullSigns` and no
equality case of the cell inequality. The one equality inside the cell
step is at the regular contact tetrahedron. Its score is zero, so the
scalar flag value `contact` vanishes (`contact_eq_zero`, `FourSiteSigns`).
-/
noncomputable section
namespace D4.Cell.Flag

/-- The scalar flag comparison gives the sign of every full cell. -/
theorem signs_of_comparison (cmp : Comparison) : FullSigns :=
  fullSignsOfFourFive (signs_four cmp) (signs_five cmp contact_eq_zero.ge anglePair)

end D4.Cell.Flag

namespace D4.Cell

/-- Every legal full cell has nonnegative score. -/
theorem cell_signs : FullSigns := Flag.signs_of_comparison Flag.comparison

end D4.Cell
