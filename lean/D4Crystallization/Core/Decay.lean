-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.PeriodicRigidity
public import D4Crystallization.Proofs.Shells
public import D4Crystallization.Proofs.Moments
public import D4Crystallization.Proofs.LJUpper
public import Mathlib.Tactic

/-!
# The potentials of the paper decay fast enough
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

private lemma summable_scaled_norm_rpow (a t : ℝ) (ha : 0 < a) (ht : 4 < t) :
    Summable (fun v : Hnz => (a * (‖(v : E4)‖ / 4)) ^ (-t)) := by
  have hs : Summable (fun v : Hnz => ‖(v : E4)‖ ^ (-t)) :=
    summable_H_subset (S := Hnz) (fun _ hv => hv.1) ht
  convert hs.mul_left ((a / 4) ^ (-t)) using 1
  funext v
  rw [show a * (‖(v : E4)‖ / 4) = (a / 4) * ‖(v : E4)‖ by ring,
    Real.mul_rpow (by positivity : 0 ≤ a / 4) (norm_nonneg _)]

private lemma steep_antitone {η u0 K δ0 : ℝ} {V : ℝ → ℝ}
    (hV : SteepClass η u0 K δ0 V) : AntitoneOn V (Set.Ioi 0) := by
  first
  | exact
      (strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
        hV.contDiffOn.continuousOn
        (fun r hr => hV.deriv_neg r (by simpa using hr))).antitoneOn
  | exact
      ((convex_Ioi (0 : ℝ)).strictAntiOn_of_deriv_neg
        hV.contDiffOn.continuousOn
        (fun r hr => hV.deriv_neg r (by simpa using hr))).antitoneOn

/-- A shell immediately below `r` supplies a far vector of comparable length. -/
private lemma far_vector_below {r : ℝ} (hr : 4 ≤ r) :
    ∃ v : Hfar, r / 2 ≤ ‖(v : E4)‖ ∧ ‖(v : E4)‖ ≤ r := by
  let k : ℕ := ⌊r ^ 2 / 4⌋₊
  have hkle : (k : ℝ) ≤ r ^ 2 / 4 :=
    Nat.floor_le (by positivity)
  have hklt : r ^ 2 / 4 < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hr_sq : 16 ≤ r ^ 2 := by
    nlinarith [sq_nonneg (r - 4)]
  have hk1 : 1 ≤ k := by
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := by
      nlinarith
    exact_mod_cast hk1'
  obtain ⟨v, hvH, hv_sq⟩ := sec1_1_H_norms_proof.2.2 k hk1
  have hvfar : 8 ≤ ‖v‖ ^ 2 := by
    nlinarith
  refine ⟨⟨v, hvH, hvfar⟩, ?_, ?_⟩
  · change r / 2 ≤ ‖v‖
    apply (sq_le_sq₀ (by linarith : 0 ≤ r / 2) (norm_nonneg v)).mp
    nlinarith
  · change ‖v‖ ≤ r
    apply (sq_le_sq₀ (norm_nonneg v) (by linarith : 0 ≤ r)).mp
    nlinarith

/-- Boundedness of individual tail summands gives a pointwise polynomial bound. -/
private lemma steep_polynomial_bound {η u0 K δ0 : ℝ} {V : ℝ → ℝ}
    (hV : SteepClass η u0 K δ0 V) (hanti : AntitoneOn V (Set.Ioi 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 / 2 ≤ r → r ^ 12 * V r ≤ C := by
  let f : Hfar → ℝ := fun v =>
    ‖(v : E4)‖ ^ 12 * (V ‖(v : E4)‖ + |deriv V ‖(v : E4)‖|)
  have hf : Summable f := hV.tail_summable
  have hf0 : ∀ v, 0 ≤ f v := by
    intro v
    have hvpos : 0 < ‖(v : E4)‖ := by
      apply norm_pos_iff.mpr
      intro hv0
      have hvfar := v.property.2
      norm_num [hv0] at hvfar
    exact mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (add_nonneg (hV.pos _ hvpos).le (abs_nonneg _))
  let T : ℝ := ∑' v, f v
  have hT : 0 ≤ T := tsum_nonneg hf0
  have hhalf : 0 ≤ V (1 / 2) := (hV.pos _ (by norm_num)).le
  refine ⟨(4 : ℝ) ^ 12 * V (1 / 2) + 4096 * T, by positivity, ?_⟩
  intro r hr
  have hrpos : 0 < r := by linarith
  by_cases hr4 : 4 ≤ r
  · obtain ⟨v, hlow, hupp⟩ := far_vector_below hr4
    have hvpos : 0 < ‖(v : E4)‖ := by linarith
    have hmon : V r ≤ V ‖(v : E4)‖ :=
      hanti hvpos hrpos hupp
    have hsingle : f v ≤ T := by
      first
      | exact hf.le_tsum v (fun w _ => hf0 w)
      | exact hf.le_tsum v hf0
    have hterm : ‖(v : E4)‖ ^ 12 * V r ≤ T := by
      calc
        ‖(v : E4)‖ ^ 12 * V r ≤
            ‖(v : E4)‖ ^ 12 *
              (V ‖(v : E4)‖ + |deriv V ‖(v : E4)‖|) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hmon.trans (le_add_of_nonneg_right (abs_nonneg _))
        _ ≤ T := hsingle
    have hpow : r ^ 12 ≤ 4096 * ‖(v : E4)‖ ^ 12 := by
      calc
        r ^ 12 ≤ (2 * ‖(v : E4)‖) ^ 12 := by
          gcongr <;> linarith
        _ = 4096 * ‖(v : E4)‖ ^ 12 := by ring
    calc
      r ^ 12 * V r ≤ (4096 * ‖(v : E4)‖ ^ 12) * V r :=
        mul_le_mul_of_nonneg_right hpow (hV.pos _ hrpos).le
      _ = 4096 * (‖(v : E4)‖ ^ 12 * V r) := by ring
      _ ≤ 4096 * T := mul_le_mul_of_nonneg_left hterm (by norm_num)
      _ ≤ (4 : ℝ) ^ 12 * V (1 / 2) + 4096 * T :=
        le_add_of_nonneg_left (by positivity)
  · have hmon : V r ≤ V (1 / 2) :=
      hanti (by norm_num) hrpos hr
    have hpow : r ^ 12 ≤ (4 : ℝ) ^ 12 := by
      gcongr <;> linarith
    calc
      r ^ 12 * V r ≤ (4 : ℝ) ^ 12 * V (1 / 2) :=
        mul_le_mul hpow hmon (hV.pos _ hrpos).le (by positivity)
      _ ≤ (4 : ℝ) ^ 12 * V (1 / 2) + 4096 * T :=
        le_add_of_nonneg_right (by positivity)

theorem latticeDecay_steep (η u0 K δ0 : ℝ) (V : ℝ → ℝ)
    (hV : SteepClass η u0 K δ0 V) : LatticeDecay V := by
  have hanti := steep_antitone hV
  refine ⟨V, hanti, ?_, hV.contDiffOn.continuousOn, ?_⟩
  · intro r hr
    exact le_of_eq (abs_of_pos (hV.pos r (by linarith)))
  · obtain ⟨C, hC, hbound⟩ := steep_polynomial_bound hV hanti
    have hs12 : Summable (fun v : Hnz => (‖(v : E4)‖ / 4) ^ (-(12 : ℝ))) := by
      simpa only [one_mul] using
        summable_scaled_norm_rpow 1 12 (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le ?_ ?_ (hs12.mul_left C)
    · intro v
      have hvmin := sec1_1_H_norms_proof.1 (v : E4) v.property.1 v.property.2
      exact (hV.pos _ (by linarith)).le
    · intro v
      have hvmin := sec1_1_H_norms_proof.1 (v : E4) v.property.1 v.property.2
      have hrmin : (1 / 2 : ℝ) ≤ ‖(v : E4)‖ / 4 := by linarith
      have hrpos : 0 < ‖(v : E4)‖ / 4 := by linarith
      have hb := hbound (‖(v : E4)‖ / 4) hrmin
      change V (‖(v : E4)‖ / 4) ≤ C * (‖(v : E4)‖ / 4) ^ (-(12 : ℝ))
      rw [Real.rpow_neg hrpos.le]
      have hp12 :
          (‖(v : E4)‖ / 4) ^ (12 : ℝ) =
            (‖(v : E4)‖ / 4) ^ (12 : ℕ) :=
        Real.rpow_natCast _ _
      rw [hp12]
      have hquot :
          V (‖(v : E4)‖ / 4) ≤ C / (‖(v : E4)‖ / 4) ^ 12 := by
        apply (le_div_iff₀ (pow_pos hrpos 12)).mpr
        nlinarith only [hb]
      simpa only [div_eq_mul_inv] using hquot

theorem latticeDecay_lj (s : ℝ) (hs : 5 < s) : LatticeDecay (ljW s) := by
  have hscale : 0 < ljScale s := LJUpperAux.ljScale_pos hs
  refine ⟨fun r =>
    (ljScale s * r) ^ (-2 * s) + 2 * (ljScale s * r) ^ (-s),
    ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hxpos : 0 < ljScale s * x := mul_pos hscale hx
    have hxy' : ljScale s * x ≤ ljScale s * y :=
      mul_le_mul_of_nonneg_left hxy hscale.le
    have h2 :
        (ljScale s * y) ^ (-2 * s) ≤ (ljScale s * x) ^ (-2 * s) :=
      Real.rpow_le_rpow_of_nonpos hxpos hxy' (by linarith)
    have h1 :
        (ljScale s * y) ^ (-s) ≤ (ljScale s * x) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hxpos hxy' (by linarith)
    dsimp only
    linarith
  · intro r hr
    change |(ljScale s * r) ^ (-2 * s) - 2 * (ljScale s * r) ^ (-s)| ≤
      (ljScale s * r) ^ (-2 * s) + 2 * (ljScale s * r) ^ (-s)
    have hp : 0 < ljScale s * r := mul_pos hscale (by linarith)
    have h2 : 0 ≤ (ljScale s * r) ^ (-2 * s) :=
      Real.rpow_nonneg hp.le _
    have h1 : 0 ≤ (ljScale s * r) ^ (-s) :=
      Real.rpow_nonneg hp.le _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro r hr
    have hp : 0 < ljScale s * r := mul_pos hscale hr
    have hc : ContinuousAt (fun x : ℝ => ljScale s * x) r :=
      continuousAt_const.mul continuousAt_id
    have h2 : ContinuousAt (fun x : ℝ => (ljScale s * x) ^ (-2 * s)) r :=
      hc.rpow_const (Or.inl (ne_of_gt hp))
    have h1 : ContinuousAt (fun x : ℝ => (ljScale s * x) ^ (-s)) r :=
      hc.rpow_const (Or.inl (ne_of_gt hp))
    exact (h2.sub (continuousAt_const.mul h1)).continuousWithinAt
  · have h2 :
        Summable (fun v : Hnz =>
          (ljScale s * (‖(v : E4)‖ / 4)) ^ (-2 * s)) := by
      simpa only [neg_mul] using
        summable_scaled_norm_rpow (ljScale s) (2 * s) hscale (by linarith)
    have h1 :
        Summable (fun v : Hnz =>
          (ljScale s * (‖(v : E4)‖ / 4)) ^ (-s)) :=
      summable_scaled_norm_rpow (ljScale s) s hscale (by linarith)
    exact h2.add (h1.mul_left 2)

end D4Crystallization
