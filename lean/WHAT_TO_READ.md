# What to read

The proofs are checked by Lean. What a reader has to judge is whether the definitions and the statements say what the paper says. `RegistryChallenge.lean` holds both in one file that imports Mathlib only, with open proofs. `lake comparator` checks that the library proves exactly these statements.

## The definitions

They are in `D4Crystallization/Defs.lean`, in this order. Numbers in parentheses are the equations of the paper.

1. **The lattice.** `D4`, and `H = √2 D₄` in the coordinates (1.2). The balls of radius 1 around `H` touch, and `H` has density `1/8`.
2. **The potential.** `Estar`, `Dforce`, `Ppress`, `Xi` are `E_*`, `D`, `P`, `Ξ` of (1.4) and (1.7), and `SteepClass` is the class `𝒱(η, u₀, K, δ₀)` with (1.5) to (1.7).
3. **Finite sets.** `pairEnergy` counts every pair twice, as the paper does. `pressureLHS` is the left side of (1.10), and `minRiesz`, `ljMin` are the infima of the energies of `N` points.
4. **Infinite sets.** `lowerDensity`, `upperDensity`, `lowerEnergy`, `upperEnergy` are limits over balls around the origin, with values in `[0, ∞]`.
5. **The count of Li.** `cubicCount` is `B_X(p)` of (1.8), and `LiLocalCount` is Proposition 2.1 of Li.
6. **Theorem 1.2.** `deficit`, `defectSites`, `interfaceSites`, `contactStrain` are `w_p`, `D_τ`, the interface and `Q`. `CoercivePressure` is the theorem for given constants.
7. **Periodic sets and point processes.** `IsPeriodicWith`, `periodEnergy`, `IsStationaryProcess`, `intensity`, `palmEnergy`.
8. **Rectifiable sets.** `IsCompactRectifiable`, `IsCPDWeight`, `minWeightedRiesz`, `weightedHausdorff`. The Hausdorff measure is normalized such that the unit cube has measure 1.
9. **Finite rearrangements.** `energyChange` and `StrictlyStable` belong to Corollary 1.6.
10. **The three parts of Theorem 1.3** for a density: `IsGroundState`, `IsPeriodicallyUnique`, `IsStationaryRigid`.
11. **At the end:** the 24 roots `R`, Voronoi cells and others, which only the smaller results and the proofs use.

## The theorems

The main theorems are in `D4Crystallization/Paper/MainTheorems.lean`, Lemma 1.1 and smaller results in `D4Crystallization/Paper/Statements.lean`.

| Paper | Lean | Hypothesis |
|---|---|---|
| Theorem 1.2, Theorem 1.3 and the repulsive case of Corollary 1.6, with the same constants | `theorems_1_2_and_1_3` | Li |
| Theorem 1.3 for the Gaussian at low density | `theorem_1_3_gaussian` | Li |
| Theorem 1.4 (1) | `theorem_1_4_cube` | Li |
| Theorem 1.4 (2) | `theorem_1_4_rectifiable` | Li |
| Theorem 1.5 (1) | `theorem_1_5_surface` | Li |
| Theorem 1.5 (2) | `theorem_1_5_periodic` | Li |
| Corollary 1.6, Lennard–Jones case | `corollary_1_6_lennard_jones` | Li |
| Lemma 1.1 | `lemma_1_1_gaussian_riesz`, `lemma_1_1_stretched_yukawa` | none |

## How the proofs go

Given this proposition of Li, Lean proves the main theorems as printed, without the value for `S⁴` and without the remark on smooth manifolds in Theorem 1.4 (2). In several places it takes another way than the paper. The files named here are in `D4Crystallization/Core/`, if no other folder is named.

- **Near a site with a small deficit** (`StarCompactness`, `StarSteps`, `StarRigidity`, `Produce`). If the count of Li is almost 24, the neighbors are close to a rotated 24-cell. This follows from the case of equality in Li's proposition by compactness. An elementary argument with the angles between opposite points of an octahedron then shows that the distance to the 24-cell is at most a constant times the errors of the contact lengths. No other result about the 24-cell is needed.
- **Section 3** (`SectorScore`, `SlabStability`, `IdealSimplex`, `MixedSector`, `GlobalSteps`, `GlobalVolume`). The union of the balls is cut into sectors as in the sphere packing proof. The scores of each sector have a nonnegative sum by the inequalities in `LiCells`. Near a perfect piece of the lattice the scores are compared with those of the lattice.
- **Lemma 4.1** (`ConeVolume`, `SmallSets`, `VoronoiLower`). Averages over half turns and convexity show that a cone of the 24-cell, cut by a plane at distance 1 whose normal is close to the ideal one, has at least the volume that it has in the 24-cell. This gives the part that is linear in the strains without any error. Only two small sets near the ridges and the vertices of the 24-cell give errors, and they are quadratic.
- **Lemma 5.1** (`Patch`, `ShellTools`, `ShellField`, `ShellSum`, `QuadraticForm`). For each lattice vector the squared distances are added up over all sites with an undisturbed neighborhood and over all symmetries of the 24 roots. These sums satisfy the parallelogram law up to a small error, so they are almost a multiple of the squared length. This takes the place of the linear expansion and of the averages over root paths.
- **Theorem 1.2** (`FarRepulsive`, `Pressure`) puts the volume, the first shell and the distant shells together.
- **Theorem 1.3 (2), (3), Theorem 1.5 (2) and Corollary 1.6** (`DefectCost`, `CostBounds`, `Periodic…`, `StationaryRigidity…`, `Stability…`). One local cost says how far a site is from having 24 neighbors at distance 2. For each potential of these theorems the energy of a finite set above the lattice value, with the pressure term where the potential needs one, is at least a fixed positive multiple of the sum of all costs. If all costs of a nonempty locally finite set are zero, it is a rigid motion of `H`.
- **Theorem 1.4 (1)** (`RieszLower`, `RieszLimit`, `Cube…` in the folder `Proofs`). The lower bound for the cube comes from Theorem 1.2, and the upper bound from a piece of the lattice.
- **Theorem 1.4 (2)** (`Rect…`). The paper carries the constant from the cube to all sets with the limit theorem of Borodachov, Hardin and Saff. Lean does not use that theorem. By Rademacher's theorem a rectifiable set consists, up to a part of small measure, of finitely many compact pieces with maps to `ℝ⁴` that hardly change the distances and on which the weight is nearly constant. For the upper bound, each piece gets points of a translated lattice whose cells have the right volume. For the lower bound, the inequality of Theorem 1.2 is used on each piece at a small scale. It is linear in the number of points and in the volume, so the pieces add up. A count of volumes shows that few points with distances of at least the order of this scale lie away from the pieces.
- **Theorem 1.5** (`LJBasics`, `FarLennardJones`, `CoerciveLJ…`, `SurfaceCount`). The inequality (7.7) without pressure is proved with the same estimates for the shells as Theorem 1.2, in the scale in which the best lattice is `H`. No volume is needed. The inequality of Loomis and Whitney bounds the number of sites without a full set of neighbors from below.
- **The Gaussian** (`LatticeDensity`, `Scaling`, `ScalingProcess`) follows from Theorem 1.3 by scaling.

## Points where Lean says it differently

- **The constants.** The theorems say that thresholds such as `a₀`, `s₀`, `s₁` and `ρ₀` exist. They give no numbers. Each theorem has its own threshold, and for larger `s` the statements stay true, so the largest one serves for all of them.
- **The interface in Theorem 1.2.** For every finite `X` and every maximal `2/(1 + η)`-separated `Z ⊆ X` there is a number `j` with `2 ≤ j ≤ J` that does not depend on `V`. The interface consists of all sites of `Z` within distance `j L` of a defective site, measured in `(1 + η) Z`. It has at most `(J L + 1)⁴ b` sites. Every other site has exactly 24 neighbors nearer than 2.2 in this scale, and every further point of `Z` has a distance of at least 5/2 in `Z`.
- **More than printed.** The Palm energy of a stationary simple point process of intensity `1/8` is at least `E_*`. The paper says this only for the case of equality. The Gaussian case has all three parts of Theorem 1.3. `theorem_1_5_periodic` also says that the energy sums converge.
- **The Palm energy** is written as the expected energy of the points in the unit cube `[0,1)⁴` divided by the intensity.
- **Theorem 1.4 (2)** needs no condition on the measure of `A`. If the measure or the integral is zero, the limit is `∞`.
- **A probability space** of a stationary process is a type in `Type`. This is no restriction, because the law on the sets of points is such a process. This remark is not formalized.
- **`minRiesz` and `ljMin`** are infima of real numbers. `theorem_1_5_surface` says that the energies are bounded from below. Riesz energies are not negative.
