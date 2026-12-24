-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PackingWindow
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

/-!
# Upper densities on translated balls

The supremum runs over all centres separately for each radius. All density
statements use the same finite, geometric premise.
Paper: the window bound `eq:window` of `sec:intro`, used in `sec:window`.
-/

noncomputable section
namespace D4
namespace Window4
open MeasureTheory Metric Filter Real
open scoped Topology

def upperDensity (X : Set E) : ℝ :=
  limsup (fun t : ℝ => ⨆ y : E, fraction X y t) atTop

def upperCentres (X : Set E) : ℝ :=
  limsup (fun t : ℝ => ⨆ y : E, centreRatio X y t) atTop

theorem fractionNonneg (X : Set E) (y : E) (t : ℝ) : 0 ≤ fraction X y t :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem centreNonneg (X : Set E) (y : E) (t : ℝ) : 0 ≤ centreRatio X y t :=
  div_nonneg (Nat.cast_nonneg _) measureReal_nonneg

/-- A radius-independent enlargement has no effect on the limiting factor. -/
theorem growthLimit {ι : Type*} {f : Filter ι} {r : ι → ℝ} (hr : Tendsto r f atTop)
    (c d : ℝ) : Tendsto (fun i => c * (1 + d / r i) ^ 4) f (𝓝 c) := by
  have h : Tendsto (fun i => c * (1 + d / r i) ^ 4) f (𝓝 (c * (1 + (0 : ℝ)) ^ 4)) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add (hr.const_div_atTop d)).pow 4)
  simpa using h

theorem limsupMajorant {ι : Type*} {f : Filter ι} [NeBot f]
    {r u : ι → ℝ} (hr : Tendsto r f atTop)
    {c d : ℝ} (hn : ∀ᶠ i in f, 0 ≤ u i)
    (bound : ∀ᶠ i in f, u i ≤ c * (1 + d / r i) ^ 4) :
    limsup u f ≤ c := by
  have hl := growthLimit hr c d
  exact (limsup_le_limsup bound (isCoboundedUnder_le_of_eventually_le f hn)
    hl.isBoundedUnder_le).trans_eq hl.limsup_eq

/-- Explicit boundedness ensures that the real supremum over translates exists. -/
theorem limsupSup {q : E → ℝ → ℝ} {c d : ℝ} (nn : ∀ y t, 0 ≤ q y t)
    (bound : ∀ y t, 0 < t → q y t ≤ c * (1 + d / t) ^ 4) :
    limsup (fun t : ℝ => ⨆ y : E, q y t) atTop ≤ c := by
  apply limsupMajorant (r := fun t : ℝ => t) tendsto_id (d := d)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have b : BddAbove (Set.range (fun y => q y t)) :=
      ⟨_, Set.forall_mem_range.mpr fun y => bound y t ht⟩
    exact (nn 0 t).trans (le_ciSup b 0)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact ciSup_le fun y => bound y t ht

theorem upper (law : FiniteEnlargement) {X : Set E} (h : Packing X) :
    upperDensity X ≤ π ^ 2 / 16 :=
  limsupSup (d := 1 + √2) (fractionNonneg X) fun y _ ht => finiteWindow law h y ht

theorem upperCentreBound (law : FiniteEnlargement) {X : Set E} (h : Packing X) :
    upperCentres X ≤ 1 / 8 :=
  limsupSup (d := √2) (centreNonneg X) fun y _ ht => finiteCentres law h y ht


end Window4
end D4
