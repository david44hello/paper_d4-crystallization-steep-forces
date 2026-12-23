-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.WindowLimit

@[expose] public section

/-!
# Finite lower bounds for the covered fraction

Unlike the upper bound, this direction needs the disjointness of the open
unit balls. An exact covering estimate on the centre count, even with a fixed
loss in the radius, gives a lower bound for the very same upper density.
Paper: the window bound `eq:window` of `sec:intro`, used in `sec:window`.
-/

noncomputable section
namespace D4
namespace Window4
open MeasureTheory Metric Filter Real

theorem fractionLeOne (X : Set E) (y : E) (t : ℝ) : fraction X y t ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono Set.inter_subset_left measure_closedBall_lt_top.ne)
    measureReal_nonneg

theorem fractionLeSup (X : Set E) (y : E) (t : ℝ) :
    fraction X y t ≤ ⨆ z : E, fraction X z t :=
  le_ciSup (f := fun z => fraction X z t)
    ⟨1, Set.forall_mem_range.mpr fun z => fractionLeOne X z t⟩ y

theorem supBound (X : Set E) :
    IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ => ⨆ y : E, fraction X y t) :=
  isBoundedUnder_of_eventually_le (a := 1) <|
    Eventually.of_forall fun t => ciSup_le fun y => fractionLeOne X y t

theorem lowerBound {X : Set E} (h : Packing X) (y : E) (r : ℝ) :
    π ^ 2 / 2 * count X y r ≤ covered X y (r + 1) := by
  have f := finiteSelection h y r
  let s := f.toFinset
  have se : (s : Set E) = X ∩ closedBall y r := f.coe_toFinset
  have disj : Set.PairwiseDisjoint (s : Set E) (fun x => ball x 1) := by
    rw [se]
    intro x hx z hz ne
    apply ball_disjoint_ball
    linarith only [h hx.1 hz.1 ne]
  have sub : (⋃ x ∈ s, ball x 1) ⊆ closedBall y (r + 1) ∩ region X 1 := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    have mem : x ∈ X ∩ closedBall y r := se ▸ (show x ∈ (s : Set E) from hx)
    have m := ball_subset_closedBall hzx
    exact ⟨regionSubset X y r 1 (Set.mem_iUnion₂.mpr ⟨x,mem,m⟩), Set.mem_iUnion₂.mpr ⟨x,mem.1,m⟩⟩
  have sum := measureReal_biUnion_finset (μ := volume) disj (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)
  have unit (x : E) : volume.real (ball x 1) = π ^ 2 / 2 := by
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball, ballVolume _ zero_le_one,
      one_pow, mul_one]
  rw [count, ← se, Set.ncard_coe_finset, covered]
  simp only [unit, Finset.sum_const, nsmul_eq_mul] at sum
  rw [mul_comm, ← sum]
  exact measureReal_mono sub (measure_ne_top_of_subset Set.inter_subset_left
    measure_closedBall_lt_top.ne)

theorem lowerWindow {X : Set E} (h : Packing X) {B : ℝ} (hB : 0 ≤ B)
    (cover : ∀ t : ℝ, 0 < t → volume.real (closedBall (0 : E) t) ≤ 8 * count X 0 (t + B))
    {t : ℝ} (ht : B + 1 < t) :
    π ^ 2 / 16 * (1 + (-(B + 1)) / t) ^ 4 ≤ fraction X 0 t := by
  have pos : 0 < t := by linarith
  have hsmall := cover (t - (B + 1)) (sub_pos.mpr ht)
  rw [ballVolume _ (sub_pos.mpr ht).le, show t - (B + 1) + B = t - 1 by ring] at hsmall
  have l := lowerBound h 0 (t - 1)
  rw [sub_add_cancel] at l
  rw [fraction, ballVolume _ pos.le]
  apply (le_div_iff₀ (by positivity : 0 < π ^ 2 / 2 * t ^ 4)).mpr
  calc
    _ = π ^ 2 / 16 * (π ^ 2 / 2 * (t - (B + 1)) ^ 4) := by field_simp; ring
    _ ≤ _ := by
      linarith only [l, mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ π ^ 2 / 16)]

theorem lowerOfCount {X : Set E} (h : Packing X) {B : ℝ} (hB : 0 ≤ B)
    (cover : ∀ t : ℝ, 0 < t → volume.real (closedBall (0 : E) t) ≤ 8 * count X 0 (t + B)) :
    π ^ 2 / 16 ≤ upperDensity X := by
  have g := growthLimit (r := fun t : ℝ => t) tendsto_id (π ^ 2 / 16) (-(B+1))
  refine g.limsup_eq.symm.le.trans (limsup_le_limsup ?_ g.isCoboundedUnder_le (supBound X))
  filter_upwards [eventually_gt_atTop (B + 1)] with t ht
  exact (lowerWindow h hB cover ht).trans (fractionLeSup X 0 t)


end Window4
end D4
