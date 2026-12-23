-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.ShellUse
public import Mathlib.Analysis.Convex.Deriv

/-!
# The energy of the distant pairs for a steep repulsive potential
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- A convex function lies above its tangent, in the squared distance. -/
theorem tangent_sq {V : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 2) V) {l d : ℝ} (hl : 2 ≤ l) (hd : 2 ≤ d) (hdiff : DifferentiableAt ℝ V l)
    (hneg : deriv V l ≤ 0) : V l + deriv V l / (2 * l) * (d ^ 2 - l ^ 2) ≤ V d := by
  have h1 : V l + deriv V l * (d - l) ≤ V d := by
    rcases lt_trichotomy d l with h | h | h
    · have h2 := hconv.slope_le_deriv (Set.mem_Ici.2 hd) (Set.mem_Ici.2 hl) h hdiff
      rw [slope_def_field, div_le_iff₀ (by linarith)] at h2
      linarith
    · subst h
      simp
    · have h2 := hconv.deriv_le_slope (Set.mem_Ici.2 hl) (Set.mem_Ici.2 hd) h hdiff
      rw [slope_def_field, le_div_iff₀ (by linarith)] at h2
      linarith
  have h3 : deriv V l / (2 * l) * (d ^ 2 - l ^ 2) = deriv V l * (d - l) + deriv V l * ((d - l) ^ 2 / (2 * l)) := by
    field_simp
    ring
  have h4 : deriv V l * ((d - l) ^ 2 / (2 * l)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
  linarith

/-- One shell: the average over the frames of the energies of its pairs. -/
theorem shell_energy_repulsive {C : ℝ} (hC : 0 < C) {Z G : Finset E4} (hGZ : G ⊆ Z) (S : ShellData C Z G) {V : ℝ → ℝ}
    (hpos : ∀ r : ℝ, 0 < r → 0 < V r) (hneg : ∀ r : ℝ, 0 < r → deriv V r < 0) (hconv : ConvexOn ℝ (Set.Ici 2) V)
    (hdiff : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ V r) (v : Hfar) :
    letI := S.fintype
    Z.card * V ‖(v : E4)‖ + strainSum Z G / 48 * (‖(v : E4)‖ * deriv V ‖(v : E4)‖) -
        C * errorF Z G * (‖(v : E4)‖ ^ 12 * (V ‖(v : E4)‖ + |deriv V ‖(v : E4)‖|)) ≤
      (Fintype.card S.ι : ℝ)⁻¹ * ∑ p ∈ S.reg ‖(v : E4)‖, ∑ i, V ‖S.site p i v - p‖ := by
  letI := S.fintype
  haveI := S.nonempty
  have hl := Hfar_norm_two v
  have hlin := S.linear v v.2.1 hl
  have hbad := S.bad ‖(v : E4)‖ hl
  have hreg : S.reg ‖(v : E4)‖ ⊆ Z := (S.reg_subset _).trans hGZ
  have hcard : (Z.card : ℝ) = (Z \ S.reg ‖(v : E4)‖).card + (S.reg ‖(v : E4)‖).card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hreg).symm
  have hsum : ∑ p ∈ S.reg ‖(v : E4)‖, ∑ i, (V ‖(v : E4)‖ + deriv V ‖(v : E4)‖ / (2 * ‖(v : E4)‖) * (‖S.site p i v - p‖ ^ 2 - ‖(v : E4)‖ ^ 2)) ≤
      ∑ p ∈ S.reg ‖(v : E4)‖, ∑ i, V ‖S.site p i v - p‖ := by
    refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun i _ => ?_
    exact tangent_sq hconv hl (by linarith [(S.site_far p i v hp).2.1]) (hdiff _ (by linarith)) (hneg _ (by linarith)).le
  have hm : (0 : ℝ) < Fintype.card S.ι := by exact_mod_cast Fintype.card_pos
  have hexp : (Fintype.card S.ι : ℝ)⁻¹ * ∑ p ∈ S.reg ‖(v : E4)‖,
      ∑ i, (V ‖(v : E4)‖ + deriv V ‖(v : E4)‖ / (2 * ‖(v : E4)‖) * (‖S.site p i v - p‖ ^ 2 - ‖(v : E4)‖ ^ 2)) =
      (S.reg ‖(v : E4)‖).card * V ‖(v : E4)‖ + deriv V ‖(v : E4)‖ / (2 * ‖(v : E4)‖) *
        ((Fintype.card S.ι : ℝ)⁻¹ * ∑ p ∈ S.reg ‖(v : E4)‖, ∑ i, (‖S.site p i v - p‖ ^ 2 - ‖(v : E4)‖ ^ 2)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hm.le))
  rw [hexp]
  have hVpos := hpos ‖(v : E4)‖ (by linarith)
  have hVneg := hneg ‖(v : E4)‖ (by linarith)
  have hF := errorF_nonneg Z G
  generalize (Fintype.card S.ι : ℝ)⁻¹ * ∑ p ∈ S.reg ‖(v : E4)‖, ∑ i, (‖S.site p i v - p‖ ^ 2 - ‖(v : E4)‖ ^ 2) = X at *
  generalize ((S.reg ‖(v : E4)‖).card : ℝ) = N at *
  generalize ((Z \ S.reg ‖(v : E4)‖).card : ℝ) = N' at *
  generalize ‖(v : E4)‖ = l at *
  generalize errorF Z G = F at *
  generalize strainSum Z G = T at *
  generalize V l = a at *
  generalize deriv V l = b at *
  rw [hcard, abs_of_neg hVneg]
  have hl0 : 0 < l := by linarith
  have h1 : b / (2 * l) * (l ^ 2 / 24 * T + C * l ^ 12 * F) ≤ b / (2 * l) * X :=
    mul_le_mul_of_nonpos_left (by linarith [(abs_le.1 hlin).2]) (div_nonpos_of_nonpos_of_nonneg hVneg.le (by positivity))
  have h2 : b / (2 * l) * (l ^ 2 / 24 * T + C * l ^ 12 * F) = T / 48 * (l * b) + b * (C * l ^ 12 * F) / (2 * l) := by
    field_simp
    ring
  have h3 : b * (C * l ^ 12 * F) ≤ b * (C * l ^ 12 * F) / (2 * l) := by
    rw [le_div_iff₀ (by positivity)]
    have : b * (C * l ^ 12 * F) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hVneg.le (by positivity)
    nlinarith
  have h4 : N' * a ≤ C * l ^ 12 * F * a := by
    refine mul_le_mul_of_nonneg_right (hbad.trans ?_) hVpos.le
    have : l ^ 10 ≤ l ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    gcongr
  linarith

theorem steep_series {η u0 K δ0 : ℝ} {V : ℝ → ℝ} (hV : SteepClass η u0 K δ0 V) :
    (Summable fun v : Hfar => V ‖(v : E4)‖) ∧ Summable fun v : Hfar => ‖(v : E4)‖ * deriv V ‖(v : E4)‖ := by
  have hsum0 : Summable fun v : Hfar => V ‖(v : E4)‖ + ‖(v : E4)‖ * |deriv V ‖(v : E4)‖| := by
    have h := hV.summable.comp_injective farToNz_injective
    simpa only [Function.comp_def, farToNz_coe] using h
  constructor
  · refine Summable.of_nonneg_of_le (fun v => (hV.pos _ (by linarith [Hfar_norm v])).le) (fun v => ?_) hsum0
    have : 0 ≤ ‖(v : E4)‖ * |deriv V ‖(v : E4)‖| := by positivity
    linarith
  · refine Summable.of_norm_bounded hsum0 fun v => ?_
    rw [norm_mul, norm_norm, Real.norm_eq_abs]
    linarith [hV.pos ‖(v : E4)‖ (by linarith [Hfar_norm v])]

/-- The energies of the pairs that belong to finitely many lattice positions. -/
theorem selected_energy_le {C : ℝ} {Z G : Finset E4} (S : ShellData C Z G) {V : ℝ → ℝ} (hpos : ∀ r : ℝ, 0 < r → 0 < V r) (A : Finset Hfar) :
    letI := S.fintype
    ∑ v ∈ A, (Fintype.card S.ι : ℝ)⁻¹ * ∑ p ∈ S.reg ‖(v : E4)‖, ∑ i, V ‖S.site p i v - p‖ ≤ ∑ p ∈ G, ∑ q ∈ (Z.erase p) \ fnbrs Z p, V ‖q - p‖ := by
  letI := S.fintype
  haveI := S.nonempty
  have hm : (0 : ℝ) < Fintype.card S.ι := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ i, ∑ p ∈ G, ∑ q ∈ S.selected A p i, V ‖q - p‖ ≤ ∑ p ∈ G, ∑ q ∈ (Z.erase p) \ fnbrs Z p, V ‖q - p‖ := by
    intro i
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg (S.selected_subset A p i) fun q hq _ => ?_
    have hne := (Finset.mem_erase.1 (Finset.mem_sdiff.1 hq).1).1
    exact (hpos _ (norm_pos_iff.2 (sub_ne_zero.2 hne))).le
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset S.ι)) => h1 i
  rw [S.sum_selected_swap A G S.reg_subset V, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  rw [← Finset.mul_sum, inv_mul_le_iff₀ hm]
  exact h2

/-- (5.4) for a potential that is positive, decreasing and convex on `[2, ∞)`. -/
theorem far_energy_repulsive (C : ℝ) (hC : 0 < C) : ∃ C' : ℝ, 0 < C' ∧ ∀ (Z G : Finset E4), G ⊆ Z → ShellData C Z G →
    ∀ (η u0 K δ0 : ℝ) (V : ℝ → ℝ), SteepClass η u0 K δ0 V →
      Z.card * ∑' v : Hfar, V ‖(v : E4)‖ + strainSum Z G / 48 * ∑' v : Hfar, ‖(v : E4)‖ * deriv V ‖(v : E4)‖ -
          C' * errorF Z G * ∑' v : Hfar, ‖(v : E4)‖ ^ 12 * (V ‖(v : E4)‖ + |deriv V ‖(v : E4)‖|) ≤
        ∑ p ∈ G, ∑ q ∈ (Z.erase p) \ fnbrs Z p, V ‖q - p‖ := by
  refine ⟨C, hC, fun Z G hGZ S η u0 K δ0 V hV => ?_⟩
  have hdiff : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ V r := fun r hr =>
    (hV.contDiffOn.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hr)
  obtain ⟨hs1, hs2⟩ := steep_series hV
  have hs3 := hV.tail_summable
  have h1 := hs1.mul_left (Z.card : ℝ)
  have h2 := hs2.mul_left (strainSum Z G / 48)
  have h3 := hs3.mul_left (C * errorF Z G)
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← h1.tsum_add h2, ← (h1.add h2).tsum_sub h3]
  refine ((h1.add h2).sub h3).tsum_le_of_sum_le fun A => ?_
  exact (Finset.sum_le_sum fun v _ => shell_energy_repulsive hC hGZ S hV.pos hV.deriv_neg hV.convexOn hdiff v).trans (selected_energy_le S hV.pos A)

end D4Crystallization
