-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.ShellSum

/-!
# The pairs of sites that belong to a distant shell
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

theorem Hfar_norm (v : Hfar) : 14 / 5 ≤ ‖(v : E4)‖ := by
  have h := v.2.2
  nlinarith [norm_nonneg (v : E4)]

theorem Hfar_norm_two (v : Hfar) : 2 ≤ ‖(v : E4)‖ := by linarith [Hfar_norm v]

namespace ShellData

variable {C : ℝ} {Z G : Finset E4}

/-- A point of a distant shell seen from a regular site is a point of `Z` that is not a contact neighbor. -/
theorem site_far (S : ShellData C Z G) (p : E4) (i : S.ι) (v : Hfar) (hp : p ∈ S.reg ‖(v : E4)‖) :
    S.site p i v ∈ (Z.erase p) \ fnbrs Z p ∧ 27 / 10 ≤ ‖S.site p i v - p‖ ∧ |‖S.site p i v - p‖ - ‖(v : E4)‖| ≤ 1 / 10 := by
  have h1 := S.site_mem _ p hp i v v.2.1 le_rfl
  have h2 := S.site_dist _ p hp i v v.2.1 le_rfl
  have h3 := Hfar_norm v
  have h4 : 27 / 10 ≤ ‖S.site p i v - p‖ := by linarith [(abs_le.1 h2).1]
  refine ⟨Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨fun he => ?_, h1⟩, fun hf => ?_⟩, h4, h2⟩
  · rw [he, sub_self, norm_zero] at h4
    norm_num at h4
  · linarith [(Finset.mem_filter.1 hf).2.2]

/-- Different lattice positions give different points. -/
theorem site_injOn (S : ShellData C Z G) (p : E4) (i : S.ι) :
    Set.InjOn (fun v : Hfar => S.site p i v) {v : Hfar | p ∈ S.reg ‖(v : E4)‖} := by
  intro v hv w hw he
  rcases le_total ‖(v : E4)‖ ‖(w : E4)‖ with h | h
  · exact Subtype.ext (S.site_inj _ p hw i v v.2.1 w w.2.1 h le_rfl he)
  · exact Subtype.ext (S.site_inj _ p hv i v v.2.1 w w.2.1 le_rfl h he)

/-- The points selected at `p` by the positions in `A`. -/
def selected (S : ShellData C Z G) (A : Finset Hfar) (p : E4) (i : S.ι) : Finset E4 :=
  (A.filter fun v : Hfar => p ∈ S.reg ‖(v : E4)‖).image fun v : Hfar => S.site p i v

theorem selected_subset (S : ShellData C Z G) (A : Finset Hfar) (p : E4) (i : S.ι) : S.selected A p i ⊆ (Z.erase p) \ fnbrs Z p := by
  intro q hq
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
  exact (S.site_far p i v (Finset.mem_filter.1 hv).2).1

theorem sum_selected (S : ShellData C Z G) (A : Finset Hfar) (p : E4) (i : S.ι) (W : ℝ → ℝ) :
    ∑ q ∈ S.selected A p i, W ‖q - p‖ = ∑ v ∈ A.filter (fun v : Hfar => p ∈ S.reg ‖(v : E4)‖), W ‖S.site p i v - p‖ := by
  rw [selected, Finset.sum_image]
  intro v hv w hw he
  exact S.site_injOn p i (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2 (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2 he

/-- The average of `W` over the selected pairs, sorted by the lattice positions. -/
theorem sum_selected_swap (S : ShellData C Z G) (A : Finset Hfar) (B : Finset E4) (hB : ∀ l, S.reg l ⊆ B) (W : ℝ → ℝ) :
    letI := S.fintype
    ∑ i, ∑ p ∈ B, ∑ q ∈ S.selected A p i, W ‖q - p‖ =
      ∑ v ∈ A, ∑ p ∈ S.reg ‖(v : E4)‖, ∑ i, W ‖S.site p i v - p‖ := by
  letI := S.fintype
  simp only [S.sum_selected]
  have h1 : ∀ i, ∑ p ∈ B, ∑ v ∈ A.filter (fun v : Hfar => p ∈ S.reg ‖(v : E4)‖), W ‖S.site p i v - p‖ =
      ∑ v ∈ A, ∑ p ∈ S.reg ‖(v : E4)‖, W ‖S.site p i v - p‖ := by
    intro i
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hB _ h, h⟩⟩
  simp only [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_comm

end ShellData

/-- A vector of a distant shell is a nonzero vector. -/
def farToNz (v : Hfar) : Hnz := ⟨v, v.2.1, fun h => by
  have h1 := Hfar_norm v
  rw [h, norm_zero] at h1
  norm_num at h1⟩

theorem farToNz_coe (v : Hfar) : ((farToNz v : Hnz) : E4) = (v : E4) := rfl

theorem farToNz_injective : Function.Injective farToNz := by
  intro v w h
  have h1 := congrArg (fun x : Hnz => (x : E4)) h
  simp only [farToNz_coe] at h1
  exact Subtype.ext h1

/-- A radial series over the nonzero vectors of `H`: the 24 roots and the distant shells. -/
theorem tsum_shell_split (g : ℝ → ℝ) (hs : Summable fun v : Hnz => g ‖(v : E4)‖) :
    ∑' v : Hnz, g ‖(v : E4)‖ = 24 * g 2 + ∑' v : Hfar, g ‖(v : E4)‖ := by
  have hpart : Hnz = R ∪ Hfar ∧ Disjoint R Hfar := by
    constructor
    · ext v
      constructor
      · rintro ⟨hv, h0⟩
        obtain ⟨k, hk⟩ := sec1_1_H_norms_proof.2.1 v hv
        have hn := sec1_1_H_norms_proof.1 v hv h0
        by_cases h : 2 ≤ k
        · exact Or.inr ⟨hv, by linarith [show (2 : ℝ) ≤ k by exact_mod_cast h]⟩
        · exact Or.inl ⟨hv, by nlinarith [show (k : ℝ) ≤ 1 by exact_mod_cast (show k ≤ 1 by omega)]⟩
      · rintro (⟨hv, h⟩ | ⟨hv, h⟩)
        · exact ⟨hv, by intro he; rw [he, norm_zero] at h; norm_num at h⟩
        · exact ⟨hv, by intro he; rw [he, norm_zero] at h; norm_num at h⟩
    · rw [Set.disjoint_left]
      rintro v ⟨_, hv⟩ ⟨_, hw⟩
      rw [hv] at hw
      norm_num at hw
  let f : E4 → ℝ := fun v => g ‖v‖
  have hF : Summable fun v : Hfar => f v := by
    have h := hs.comp_injective farToNz_injective
    simpa only [Function.comp_def, farToNz_coe] using h
  letI := R_finite.fintype
  have hroot : (∑' v : R, f v) = 24 * g 2 := by
    have heq (v : R) : f v = g 2 := by unfold f; rw [v.property.2]
    have hcard : Nat.card R = 24 := eq_1_3_root_shell_proof.2
    simp_rw [heq]
    rw [tsum_const, hcard, nsmul_eq_mul]
    norm_num
  have h1 := Summable.tsum_union_disjoint (f := f) hpart.2 (.of_finite) hF
  rw [hroot, ← hpart.1] at h1
  exact h1

end D4Crystallization
