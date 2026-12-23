-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Rectifiable sets, step 1: a frame in `ℝ⁴` for a linear map `ℝ⁴ → ℝⁿ`
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

/-- For `t > 0` there is an invertible `M` with `⟨M v, M v'⟩ = ⟨L v, L v'⟩ + t ⟨v, v'⟩`. -/
private theorem exists_frame {n : ℕ} (L : E4 →L[ℝ] En n) {t : ℝ} (ht : 0 < t) :
    ∃ M : E4 ≃L[ℝ] E4, ∀ v v' : E4, ⟪M v, M v'⟫_ℝ = ⟪L v, L v'⟫_ℝ + t * ⟪v, v'⟫_ℝ := by
  let N : E4 →ₗ[ℝ] WithLp 2 (En n × E4) :=
    { toFun := fun v => WithLp.toLp 2 (L v, √t • v)
      map_add' := fun v v' => WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp [smul_add]))
      map_smul' := fun a v => WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp [smul_smul, mul_comm])) }
  have hNi (v v' : E4) : ⟪N v, N v'⟫_ℝ = ⟪L v, L v'⟫_ℝ + t * ⟪v, v'⟫_ℝ := by
    change ⟪WithLp.toLp 2 (L v, √t • v), WithLp.toLp 2 (L v', √t • v')⟫_ℝ = _
    rw [WithLp.prod_inner_apply]
    simp only [inner_smul_left, inner_smul_right, conj_trivial]
    rw [← mul_assoc, Real.mul_self_sqrt ht.le]
  have hinj : Function.Injective N := by
    refine (injective_iff_map_eq_zero N).mpr fun v hv => ?_
    have h := hNi v v
    rw [hv, inner_zero_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    have h2 : t * ‖v‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖L v‖]) (by positivity)
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 ht.ne'
    · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)
  let eq : E4 ≃ₗ[ℝ] LinearMap.range N := LinearEquiv.ofInjective N hinj
  have hdim : Module.finrank ℝ (LinearMap.range N) = 4 := by
    rw [← eq.finrank_eq, finrank_euclideanSpace_fin]
  let iso : LinearMap.range N ≃ₗᵢ[ℝ] E4 := ((stdOrthonormalBasis ℝ (LinearMap.range N)).reindex (finCongr hdim)).repr
  refine ⟨(eq.trans iso.toLinearEquiv).toContinuousLinearEquiv, fun v v' => ?_⟩
  have hnorm (v : E4) : ‖iso (eq v)‖ = ‖N v‖ := iso.norm_map (eq v)
  change ⟪iso (eq v), iso (eq v')⟫_ℝ = _
  rw [← hNi, real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add iso, ← map_add eq, ← map_add N,
    hnorm, hnorm, hnorm]

private theorem det_adjoint_E4 (f : E4 →ₗ[ℝ] E4) : LinearMap.det (LinearMap.adjoint f) = LinearMap.det f := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis f, LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose]
  simp

/-- The square of the determinant of such a frame. -/
private theorem frame_det {n : ℕ} (L : E4 →L[ℝ] En n) {t : ℝ} (M : E4 ≃L[ℝ] E4)
    (hM : ∀ v v' : E4, ⟪M v, M v'⟫_ℝ = ⟪L v, L v'⟫_ℝ + t * ⟪v, v'⟫_ℝ) :
    (LinearMap.det (M : E4 →ₗ[ℝ] E4)) ^ 2 =
      LinearMap.det (LinearMap.adjoint (L : E4 →ₗ[ℝ] En n) ∘ₗ (L : E4 →ₗ[ℝ] En n) + t • LinearMap.id) := by
  have h : LinearMap.adjoint (M : E4 →ₗ[ℝ] E4) ∘ₗ (M : E4 →ₗ[ℝ] E4) =
      LinearMap.adjoint (L : E4 →ₗ[ℝ] En n) ∘ₗ (L : E4 →ₗ[ℝ] En n) + t • LinearMap.id := by
    refine LinearMap.ext fun v => ext_inner_right ℝ fun v' => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
      inner_smul_left, conj_trivial, LinearMap.adjoint_inner_left]
    exact hM v v'
  rw [← h, LinearMap.det_comp, det_adjoint_E4, sq]

private theorem det_tendsto {n : ℕ} (L : E4 →L[ℝ] En n) (hL : ¬ Function.Injective L) :
    Tendsto (fun t : ℝ => LinearMap.det
      (LinearMap.adjoint (L : E4 →ₗ[ℝ] En n) ∘ₗ (L : E4 →ₗ[ℝ] En n) + t • LinearMap.id)) (𝓝 0) (𝓝 0) := by
  set S : E4 →ₗ[ℝ] E4 := LinearMap.adjoint (L : E4 →ₗ[ℝ] En n) ∘ₗ (L : E4 →ₗ[ℝ] En n)
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hform (t : ℝ) : LinearMap.det (S + t • LinearMap.id) = (LinearMap.toMatrix b b S + t • 1).det := by
    rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_id]
  have hcont : Continuous fun t : ℝ => (LinearMap.toMatrix b b S + t • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det :=
    Continuous.matrix_det (by fun_prop)
  have h0 : LinearMap.det (S + (0 : ℝ) • LinearMap.id) = 0 := by
    rw [zero_smul, add_zero]
    by_contra hne
    apply hL
    have hSinj : Function.Injective S := by
      have := (LinearMap.equivOfDetNeZero S hne).injective
      exact this
    intro v v' hvv
    apply hSinj
    change LinearMap.adjoint (L : E4 →ₗ[ℝ] En n) (L v) = LinearMap.adjoint (L : E4 →ₗ[ℝ] En n) (L v')
    rw [hvv]
  have hlim := hcont.tendsto 0
  rw [← hform 0, h0] at hlim
  exact hlim.congr fun t => (hform t).symm

private theorem frame_norm {n : ℕ} (L : E4 →L[ℝ] En n) {t : ℝ} (M : E4 ≃L[ℝ] E4)
    (hM : ∀ v v' : E4, ⟪M v, M v'⟫_ℝ = ⟪L v, L v'⟫_ℝ + t * ⟪v, v'⟫_ℝ) (v : E4) :
    ‖M v‖ ^ 2 = ‖L v‖ ^ 2 + t * ‖v‖ ^ 2 := by
  have h := hM v v
  simpa only [real_inner_self_eq_norm_sq] using h

/-- For a linear map `L : ℝ⁴ → ℝⁿ` there is an invertible `M` on `ℝ⁴` and `ρ > 0` such that `|u - L v| ≤ ρ |v|`
implies `|u| ≤ (1 + ε) |M v|`. If `L` is injective, it also implies `|M v| ≤ (1 + ε) |u|`. If not, then `|det M| ≤ ε`. -/
theorem linear_frame {n : ℕ} (L : E4 →L[ℝ] En n) (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : E4 ≃L[ℝ] E4) (ρ : ℝ), 0 < ρ ∧
      (∀ (v : E4) (u : En n), ‖u - L v‖ ≤ ρ * ‖v‖ → ‖u‖ ≤ (1 + ε) * ‖M v‖) ∧
      (Function.Injective L → ∀ (v : E4) (u : En n), ‖u - L v‖ ≤ ρ * ‖v‖ → ‖M v‖ ≤ (1 + ε) * ‖u‖) ∧
      (¬ Function.Injective L → |LinearMap.det (M : E4 →ₗ[ℝ] E4)| ≤ ε) := by
  -- `q = √t` is chosen first, then `ρ`
  have hchoice : ∃ q : ℝ, 0 < q ∧
      (Function.Injective L → ∃ a : ℝ, 0 < a ∧ (∀ v, a * ‖v‖ ≤ ‖L v‖) ∧ 4 * q ≤ ε * a) ∧
      (¬ Function.Injective L → ∀ M : E4 ≃L[ℝ] E4,
        (∀ v v' : E4, ⟪M v, M v'⟫_ℝ = ⟪L v, L v'⟫_ℝ + q ^ 2 * ⟪v, v'⟫_ℝ) → |LinearMap.det (M : E4 →ₗ[ℝ] E4)| ≤ ε) := by
    by_cases hL : Function.Injective L
    · obtain ⟨K, hK, hanti⟩ := (L : E4 →ₗ[ℝ] En n).exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hL)
      have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      refine ⟨ε * (K : ℝ)⁻¹ / 4, by positivity, fun _ => ⟨(K : ℝ)⁻¹, by positivity, fun v => ?_, by linarith⟩,
        fun h => absurd hL h⟩
      have h := hanti.le_mul_dist v 0
      simp only [dist_zero_right, map_zero] at h
      rw [inv_mul_le_iff₀ hK']
      exact h
    · have hev := (det_tendsto L hL).eventually (gt_mem_nhds (pow_pos hε 2))
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨√(r / 2), by positivity, fun h => absurd h hL, fun _ M hM => ?_⟩
      have hsq : √(r / 2) ^ 2 = r / 2 := Real.sq_sqrt (by positivity)
      rw [hsq] at hM
      have h := hball (y := r / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
      rw [← frame_det L M hM] at h
      exact (abs_lt_of_sq_lt_sq h hε.le).le
  obtain ⟨q, hq, hinj, hdet⟩ := hchoice
  obtain ⟨M, hM⟩ := exists_frame L (pow_pos hq 2)
  have hnorm := frame_norm L M hM
  have hLM (v : E4) : ‖L v‖ ≤ ‖M v‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hnorm]
    nlinarith [sq_nonneg (q * ‖v‖)]
  have hqM (v : E4) : q * ‖v‖ ≤ ‖M v‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hnorm]
    nlinarith [sq_nonneg ‖L v‖]
  have hML (v : E4) : ‖M v‖ ≤ ‖L v‖ + q * ‖v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hnorm]
    nlinarith [mul_nonneg (norm_nonneg (L v)) (mul_nonneg hq.le (norm_nonneg v))]
  -- `ρ` is at most `ε q` and at most `q`, and in the injective case at most `a / 2`
  have hrho : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε * q ∧ ρ ≤ q ∧
      (Function.Injective L → ∃ a : ℝ, 0 < a ∧ (∀ v, a * ‖v‖ ≤ ‖L v‖) ∧ 4 * q ≤ ε * a ∧ 2 * ρ ≤ a) := by
    by_cases hL : Function.Injective L
    · obtain ⟨a, ha, h1, h2⟩ := hinj hL
      refine ⟨min (min (ε * q) q) (a / 2), by positivity, (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _), fun _ => ⟨a, ha, h1, h2, ?_⟩⟩
      linarith [min_le_right (min (ε * q) q) (a / 2)]
    · exact ⟨min (ε * q) q, by positivity, min_le_left _ _, min_le_right _ _, fun h => absurd h hL⟩
  obtain ⟨ρ, hρ, hρε, hρq, hρa⟩ := hrho
  refine ⟨M, ρ, hρ, fun v u hu => ?_, fun hL v u hu => ?_, fun hL => hdet hL M hM⟩
  · have h1 : ‖u‖ ≤ ‖u - L v‖ + ‖L v‖ := by simpa using norm_add_le (u - L v) (L v)
    have h2 : ρ * ‖v‖ ≤ ε * ‖M v‖ := calc
      ρ * ‖v‖ ≤ ε * q * ‖v‖ := by gcongr
      _ = ε * (q * ‖v‖) := by ring
      _ ≤ ε * ‖M v‖ := by gcongr; exact hqM v
    linarith [hLM v]
  · obtain ⟨a, ha, h1, h2, h3⟩ := hρa hL
    have h4 : ‖L v‖ ≤ ‖u - L v‖ + ‖u‖ := by
      have := norm_sub_le u (u - L v)
      rw [sub_sub_cancel] at this
      linarith
    have h5 : a / 2 * ‖v‖ ≤ ‖u‖ := by nlinarith [h1 v, norm_nonneg v]
    have h6 : (ρ + q) * ‖v‖ ≤ ε * (a / 2 * ‖v‖) := by
      have : ρ + q ≤ ε * a / 2 := by linarith
      calc (ρ + q) * ‖v‖ ≤ ε * a / 2 * ‖v‖ := by gcongr
        _ = ε * (a / 2 * ‖v‖) := by ring
    have h7 : ε * (a / 2 * ‖v‖) ≤ ε * ‖u‖ := by gcongr
    linarith [hML v]

end D4Crystallization
