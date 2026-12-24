-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Locally finite sets as counting measures

The half-open unit cubes `cell z`, the counting measure `countOn Λ` of a set, and an s-finite kernel `gridKernel` on the
space of measures that returns every measure which is finite on the unit cubes. With it, integrals against such measures
are measurable functions of the measure.
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Classical

/-- The half-open unit cube with corner `z`. -/
def cell (z : Fin 4 → ℤ) : Set E4 := {x | ∀ i, (z i : ℝ) ≤ x i ∧ x i < z i + 1}

theorem measurableSet_coordBox (a b : ℝ) (c : Fin 4 → ℝ) : MeasurableSet {x : E4 | ∀ i, a + c i ≤ x i ∧ x i < b + c i} := by
  have h : {x : E4 | ∀ i, a + c i ≤ x i ∧ x i < b + c i} = ⋂ i, {x : E4 | a + c i ≤ x i} ∩ {x : E4 | x i < b + c i} := by
    ext x; simp
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  have hm : Measurable fun x : E4 => x i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)

theorem measurableSet_cell (z : Fin 4 → ℤ) : MeasurableSet (cell z) := by
  have h := measurableSet_coordBox 0 1 fun i => (z i : ℝ)
  simpa [cell, add_comm] using h

theorem mem_cell_iff (z : Fin 4 → ℤ) (x : E4) : x ∈ cell z ↔ ∀ i, ⌊x i⌋ = z i := by
  simp only [cell, Set.mem_setOf_eq, Int.floor_eq_iff]

theorem cell_disjoint {z w : Fin 4 → ℤ} (h : z ≠ w) : Disjoint (cell z) (cell w) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rw [mem_cell_iff] at hx hy
  exact h (funext fun i => (hx i).symm.trans (hy i))

theorem pairwise_cell_disjoint : Pairwise (Function.onFun Disjoint cell) := fun _ _ h => cell_disjoint h

theorem iUnion_cell : ⋃ z, cell z = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨fun i => ⌊x i⌋, (mem_cell_iff _ x).2 fun _ => rfl⟩

theorem cell_zero : cell 0 = unitCell := by simp [cell, unitCell]

theorem coord_abs_le (x : E4) (i : Fin 4) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

theorem norm_le_two_mul (x : E4) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ 2 * c := by
  have h1 : ‖x‖ ^ 2 ≤ (2 * c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have h2 : ∀ i, ‖x i‖ ^ 2 ≤ c ^ 2 := fun i => by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    nlinarith [h2 0, h2 1, h2 2, h2 3]
  exact le_of_sq_le_sq h1 (by positivity)

theorem cell_subset_ball (z : Fin 4 → ℤ) : ∃ ρ : ℝ, cell z ⊆ Metric.ball 0 ρ := by
  refine ⟨2 * (∑ i, |(z i : ℝ)| + 1) + 1, fun x hx => ?_⟩
  rw [mem_ball_zero_iff]
  have h : ‖x‖ ≤ 2 * (∑ i, |(z i : ℝ)| + 1) := by
    refine norm_le_two_mul x _ (by positivity) fun i => ?_
    have h1 : |(z i : ℝ)| ≤ ∑ i, |(z i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(z i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := hx i
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (z i : ℝ)]
    · linarith [le_abs_self (z i : ℝ)]
  linarith

/-! ## The counting measure of a set -/

/-- The counting measure of the points of `Λ`. -/
def countOn (Λ : Set E4) : Measure E4 := Measure.count.restrict Λ

theorem countOn_apply (Λ : Set E4) {B : Set E4} (hB : MeasurableSet B) (hΛ : MeasurableSet Λ) :
    countOn Λ B = (pointCount Λ B : ℝ≥0∞) := by
  rw [countOn, Measure.restrict_apply hB, Measure.count_apply (hB.inter hΛ), pointCount, Set.inter_comm]

theorem lintegral_countOn (Λ : Set E4) (hΛ : MeasurableSet Λ) (f : E4 → ℝ≥0∞) :
    ∫⁻ x, f x ∂countOn Λ = ∑' x : Λ, f x := by
  rw [countOn, ← lintegral_indicator hΛ, lintegral_count, tsum_subtype]

theorem setLIntegral_countOn (Λ : Set E4) (hΛ : MeasurableSet Λ) {B : Set E4} (hB : MeasurableSet B) (f : E4 → ℝ≥0∞) :
    ∫⁻ x in B, f x ∂countOn Λ = ∑' x : ↥(Λ ∩ B), f x := by
  rw [countOn, Measure.restrict_restrict hB, Set.inter_comm, ← countOn, lintegral_countOn _ (hΛ.inter hB)]

theorem LocallyFiniteSet.countable {Λ : Set E4} (h : LocallyFiniteSet Λ) : Λ.Countable := by
  have h1 : Λ = ⋃ n : ℕ, Λ ∩ Metric.ball 0 n := by
    rw [← Set.inter_iUnion, Metric.iUnion_ball_nat, Set.inter_univ]
  rw [h1]
  exact Set.countable_iUnion fun n => (h n).countable

theorem LocallyFiniteSet.measurableSet {Λ : Set E4} (h : LocallyFiniteSet Λ) : MeasurableSet Λ :=
  h.countable.measurableSet

theorem LocallyFiniteSet.finite_inter {Λ : Set E4} (h : LocallyFiniteSet Λ) {B : Set E4} {ρ : ℝ} (hB : B ⊆ Metric.ball 0 ρ) :
    (Λ ∩ B).Finite := (h ρ).subset (Set.inter_subset_inter_right _ hB)

theorem LocallyFiniteSet.image_add {Λ : Set E4} (h : LocallyFiniteSet Λ) (t : E4) :
    LocallyFiniteSet ((fun x => x + t) '' Λ) := by
  intro ρ
  refine ((h (ρ + ‖t‖)).image fun x => x + t).subset ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hb⟩
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  rw [mem_ball_zero_iff] at hb ⊢
  have h1 := norm_sub_le (x + t) t
  rw [add_sub_cancel_right] at h1
  linarith

/-- A measure is finite on the grid if all unit cubes have finite measure. -/
def GridFinite (ν : Measure E4) : Prop := ∀ z, ν (cell z) < ∞

theorem LocallyFiniteSet.gridFinite {Λ : Set E4} (h : LocallyFiniteSet Λ) : GridFinite (countOn Λ) := by
  intro z
  obtain ⟨ρ, hρ⟩ := cell_subset_ball z
  rw [countOn, Measure.restrict_apply (measurableSet_cell z), Set.inter_comm]
  exact Measure.count_apply_lt_top.2 (h.finite_inter hρ)

theorem countOn_image_add (Λ : Set E4) (hΛ : MeasurableSet Λ) (t : E4) :
    countOn ((fun x => x + t) '' Λ) = (countOn Λ).map fun x => x + t := by
  have he : MeasurableEmbedding fun x : E4 => x + t := measurableEmbedding_addRight t
  ext B hB
  rw [Measure.map_apply he.measurable hB, countOn_apply _ hB (he.measurableSet_image.2 hΛ),
    countOn_apply _ (he.measurable hB) hΛ, pointCount, pointCount, ← Set.image_inter_preimage,
    he.injective.encard_image]

/-! ## The kernel -/

theorem measurable_restrict_measure {B : Set E4} (hB : MeasurableSet B) :
    Measurable fun ν : Measure E4 => ν.restrict B := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [Measure.restrict_apply hs]
  exact Measure.measurable_coe (hs.inter hB)

/-- One piece of the kernel: the restriction of `ν` to `cell z` if the measure of the cube is in `[k, k+1)`. -/
def gridPiece (z : Fin 4 → ℤ) (k : ℕ) : Kernel (Measure E4) E4 where
  toFun ν := if (k : ℝ≥0∞) ≤ ν (cell z) ∧ ν (cell z) < k + 1 then ν.restrict (cell z) else 0
  measurable' := by
    have hm := Measure.measurable_coe (measurableSet_cell z)
    refine Measurable.ite ?_ (measurable_restrict_measure (measurableSet_cell z)) measurable_const
    exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)

theorem gridPiece_apply (z : Fin 4 → ℤ) (k : ℕ) (ν : Measure E4) :
    gridPiece z k ν = if (k : ℝ≥0∞) ≤ ν (cell z) ∧ ν (cell z) < k + 1 then ν.restrict (cell z) else 0 := rfl

instance (z : Fin 4 → ℤ) (k : ℕ) : IsFiniteKernel (gridPiece z k) := by
  refine ⟨⟨k + 1, by simp, fun ν => ?_⟩⟩
  rw [gridPiece_apply]
  split_ifs with h
  · rw [Measure.restrict_apply_univ]; exact h.2.le
  · simp

/-- The kernel that returns every measure which is finite on the unit cubes. -/
def gridKernel : Kernel (Measure E4) E4 := Kernel.sum fun p : (Fin 4 → ℤ) × ℕ => gridPiece p.1 p.2

instance : IsSFiniteKernel gridKernel := by unfold gridKernel; infer_instance

theorem tsum_gridPiece (z : Fin 4 → ℤ) (ν : Measure E4) (h : ν (cell z) < ∞) (B : Set E4) :
    ∑' k : ℕ, gridPiece z k ν B = ν.restrict (cell z) B := by
  have h1 : ((⌊(ν (cell z)).toNNReal⌋₊ : ℕ) : ℝ≥0∞) ≤ ν (cell z) := by
    conv_rhs => rw [← ENNReal.coe_toNNReal h.ne]
    exact_mod_cast Nat.floor_le zero_le
  have h2 : ν (cell z) < (⌊(ν (cell z)).toNNReal⌋₊ : ℕ) + 1 := by
    conv_lhs => rw [← ENNReal.coe_toNNReal h.ne]
    exact_mod_cast Nat.lt_floor_add_one _
  rw [tsum_eq_single ⌊(ν (cell z)).toNNReal⌋₊, gridPiece_apply, if_pos ⟨h1, h2⟩]
  intro k hk
  rw [gridPiece_apply, if_neg]
  · rfl
  · rintro ⟨h3, h4⟩
    have h5 : (k : ℝ≥0∞) < (⌊(ν (cell z)).toNNReal⌋₊ : ℕ) + 1 := h3.trans_lt h2
    have h6 : ((⌊(ν (cell z)).toNNReal⌋₊ : ℕ) : ℝ≥0∞) < k + 1 := h1.trans_lt h4
    have h7 : k < ⌊(ν (cell z)).toNNReal⌋₊ + 1 := by exact_mod_cast h5
    have h8 : ⌊(ν (cell z)).toNNReal⌋₊ < k + 1 := by exact_mod_cast h6
    omega

theorem gridKernel_eq {ν : Measure E4} (h : GridFinite ν) : gridKernel ν = ν := by
  ext B hB
  rw [gridKernel, Kernel.sum_apply' _ _ hB, ENNReal.tsum_prod (f := fun z k => gridPiece z k ν B)]
  simp_rw [fun z => tsum_gridPiece z ν (h z) B, Measure.restrict_apply hB]
  rw [← measure_iUnion (fun z w hzw => (cell_disjoint hzw).mono Set.inter_subset_right Set.inter_subset_right)
    fun z => hB.inter (measurableSet_cell z), ← Set.inter_iUnion, iUnion_cell, Set.inter_univ]

end D4Crystallization
