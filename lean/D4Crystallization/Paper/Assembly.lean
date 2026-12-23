-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.Pressure
public import D4Crystallization.Core.CostBounds
public import D4Crystallization.Core.Stability
public import D4Crystallization.Core.StationaryRigidity
public import D4Crystallization.Core.Decay
public import D4Crystallization.Core.Scaling
public import D4Crystallization.Core.ScalingProcess
public import D4Crystallization.Core.SurfaceCount
public import D4Crystallization.Core.RectLimit
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic

/-!
# Proofs of the main theorems

`LiLocalCount` is Proposition 2.1 of Li's paper on the sphere packing problem in dimension 4.
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical

private lemma assembly_defectCost_nonneg (X : Set E4) (x : E4) :
    0 ≤ defectCost X x := by
  unfold defectCost
  exact le_min (by norm_num)
    (add_nonneg (abs_nonneg _) (tsum_nonneg fun _ => sq_nonneg _))

private lemma assembly_weakPressure {V : ℝ → ℝ} {κ : ℝ}
    (hκ : 0 ≤ κ) (hW : WindowCoercive V (Ppress V) (Estar V) κ) :
    WeakPressure V := by
  intro X
  have hsum : 0 ≤ ∑ x ∈ X, defectCost (X : Set E4) x :=
    Finset.sum_nonneg fun x _ => assembly_defectCost_nonneg _ x
  calc
    (X.card : ℝ) * Estar V = Estar V * X.card := mul_comm _ _
    _ ≤ Estar V * X.card + κ * ∑ x ∈ X, defectCost (X : Set E4) x :=
      le_add_of_nonneg_right (mul_nonneg hκ hsum)
    _ ≤ pressureLHS V X := hW X

private lemma assembly_pairEnergy_image (W : ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (X : Finset E4) :
    pairEnergy W (X.image (fun x : E4 => t • x)) =
      pairEnergy (fun r => W (t * r)) X := by
  classical
  have hinj : Function.Injective (fun x : E4 => t • x) := by
    intro x y h
    have h' := congrArg (fun z : E4 => t⁻¹ • z) h
    simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using h'
  have herase (x : E4) :
      (X.image (fun z : E4 => t • z)).erase (t • x) =
        (X.erase x).image (fun z : E4 => t • z) := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, z, hz, rfl⟩
      exact ⟨z, ⟨fun h => hne (congrArg (fun w : E4 => t • w) h), hz⟩, rfl⟩
    · rintro ⟨z, ⟨hne, hz⟩, rfl⟩
      exact ⟨fun h => hne (hinj h), z, hz, rfl⟩
  unfold pairEnergy
  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [herase x, Finset.sum_image (fun a _ b _ h => hinj h)]
  apply Finset.sum_congr rfl
  intro y hy
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]

private lemma assembly_nat_rpow_three_quarters_le (n : ℕ) :
    (n : ℝ) ^ (3 / 4 : ℝ) ≤ n := by
  by_cases hn : n = 0
  · subst n
    norm_num
  · have hn1 : 1 ≤ n := by omega
    exact Real.rpow_le_self_of_one_le (by exact_mod_cast hn1) (by norm_num)

private lemma assembly_surface_card (Y Z G : Finset E4) (C : ℝ) (hC : 0 < C)
    (hZ : Z ⊆ Y)
    (hcount : (Z.card : ℝ) ≤ C * ((Z \ G).card : ℝ) ^ (4 / 3 : ℝ)) :
    (Y.card : ℝ) ^ (3 / 4 : ℝ) ≤
      (1 + C ^ (3 / 4 : ℝ)) *
        (((Y \ Z).card : ℝ) + (Z \ G).card + strainSq Z G) := by
  have hcard : (Y.card : ℝ) = ((Y \ Z).card : ℝ) + (Z.card : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hZ).symm
  have hZpow :
      (Z.card : ℝ) ^ (3 / 4 : ℝ) ≤
        C ^ (3 / 4 : ℝ) * ((Z \ G).card : ℝ) := by
    calc
      _ ≤ (C * ((Z \ G).card : ℝ) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hcount (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow hC.le (by positivity),
          ← Real.rpow_mul (by positivity)]
        norm_num
  have hm : 0 ≤ ((Y \ Z).card : ℝ) := by positivity
  have hb : 0 ≤ ((Z \ G).card : ℝ) := by positivity
  have hk : 0 ≤ C ^ (3 / 4 : ℝ) := Real.rpow_nonneg hC.le _
  have hstrain : 0 ≤ strainSq Z G := by
    unfold strainSq
    exact Finset.sum_nonneg fun p _ =>
      Finset.sum_nonneg fun q _ => sq_nonneg _
  calc
    (Y.card : ℝ) ^ (3 / 4 : ℝ) =
        (((Y \ Z).card : ℝ) + (Z.card : ℝ)) ^ (3 / 4 : ℝ) := by
      rw [hcard]
    _ ≤ ((Y \ Z).card : ℝ) ^ (3 / 4 : ℝ) +
        (Z.card : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_add_le_add_rpow (by positivity) (by positivity)
        (by norm_num) (by norm_num)
    _ ≤ ((Y \ Z).card : ℝ) +
        C ^ (3 / 4 : ℝ) * ((Z \ G).card : ℝ) :=
      add_le_add (assembly_nat_rpow_three_quarters_le _) hZpow
    _ ≤ (1 + C ^ (3 / 4 : ℝ)) *
        (((Y \ Z).card : ℝ) + (Z \ G).card + strainSq Z G) := by
      nlinarith only [hb, hstrain, mul_nonneg hk hm, mul_nonneg hk hstrain]

private lemma assembly_lj_energySet_nonempty (s : ℝ) (N : ℕ) :
    {e : ℝ | ∃ X : Finset E4, X.card = N ∧ e = pairEnergy (ljPot s) X}.Nonempty := by
  classical
  let f : ℕ → E4 := fun n => WithLp.toLp 2 (fun _ : Fin 4 => (n : ℝ))
  have hf : Function.Injective f := by
    intro a b hab
    have h := congrArg (fun x : E4 => x 0) hab
    change (a : ℝ) = (b : ℝ) at h
    exact_mod_cast h
  let X : Finset E4 := (Finset.range N).image f
  have hcard : X.card = N := by
    dsimp only [X]
    rw [Finset.card_image_of_injective _ hf, Finset.card_range]
  exact ⟨pairEnergy (ljPot s) X, X, hcard, rfl⟩

/-- The homothety `x ↦ t x` turns rigid motions into rigid motions. -/
private lemma assembly_conjugate (t : ℝ) (ht : 0 < t) (f : E4 ≃ᵢ E4) :
    ∃ g : E4 ≃ᵢ E4, ∀ x, g (t • x) = t • f x := by
  refine ⟨IsometryEquiv.mk' (fun x => t • f (t⁻¹ • x)) (fun x => t • f.symm (t⁻¹ • x)) ?_ ?_, ?_⟩
  · intro x
    simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, IsometryEquiv.apply_symm_apply,
      mul_inv_cancel₀ ht.ne']
  · refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_smul₀, f.dist_eq, dist_smul₀, ← mul_assoc, ← norm_mul, mul_inv_cancel₀ ht.ne', norm_one,
      one_mul]
  · intro x
    change t • f (t⁻¹ • t • x) = t • f x
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- Every site of a rigid motion of `H` has the same energy. -/
private lemma assembly_energy_rigid (W : ℝ → ℝ) (g : E4 ≃ᵢ E4) (F : Finset E4) (hF : F.Nonempty)
    (hsub : ∀ a ∈ F, a ∈ g '' H) : periodEnergy W (g '' H) F = ∑' v : Hnz, W ‖(v : E4)‖ := by
  have hsite : ∀ a ∈ F, ∑' y : {y : E4 // y ∈ g '' H ∧ y ≠ a}, W ‖(y : E4) - a‖ =
      ∑' v : Hnz, W ‖(v : E4)‖ := by
    intro a ha
    obtain ⟨h, hh, rfl⟩ := hsub a ha
    have hadd : ∀ v ∈ H, v + h ∈ H := by
      intro v hv
      have h1 := sec1_1_H_lattice_covolume_proof.2.1 v hv (0 - h)
        (sec1_1_H_lattice_covolume_proof.2.1 0 sec1_1_H_lattice_covolume_proof.1 h hh)
      rwa [zero_sub, sub_neg_eq_add] at h1
    let φ : Hnz → {y : E4 // y ∈ g '' H ∧ y ≠ g h} := fun v =>
      ⟨g (v + h), ⟨v + h, hadd _ v.2.1, rfl⟩, fun heq => v.2.2 (by simpa using g.injective heq)⟩
    have hφ : Function.Bijective φ := by
      constructor
      · intro v w hvw
        exact Subtype.ext (add_right_cancel (g.injective (congrArg Subtype.val hvw)))
      · rintro ⟨y, ⟨x, hx, rfl⟩, hne⟩
        refine ⟨⟨x - h, sec1_1_H_lattice_covolume_proof.2.1 x hx h hh, ?_⟩, ?_⟩
        · exact fun h0 => hne (by rw [sub_eq_zero.mp h0])
        · exact Subtype.ext (by change g (x - h + h) = g x; rw [sub_add_cancel])
    rw [← (Equiv.ofBijective φ hφ).tsum_eq]
    refine tsum_congr fun v => ?_
    change W ‖g (v + h) - g h‖ = W ‖(v : E4)‖
    rw [← dist_eq_norm, g.dist_eq, dist_eq_norm, add_sub_cancel_right]
  have hN : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
  rw [periodEnergy, Finset.sum_congr rfl hsite, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hN, one_mul]

/-- The matrix `Q₀` of (1.2) as a rigid motion, it is its own inverse. -/
private lemma assembly_Q0 : ∃ f : E4 ≃ᵢ E4, (∀ (a : ℝ) (x : E4), f (a • x) = a • f x) ∧ (∀ x, f (f x) = x) ∧
    (fun x : E4 => f ((√2 : ℝ) • x)) '' D4 = H := by
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : √(2 : ℝ) ≠ 0 := by positivity
  have hq (x : E4) : Matrix.toEuclideanLin Q0 x =
      WithLp.toLp 2 ![(x 0 + x 1) / √2, (x 0 - x 1) / √2, (x 2 + x 3) / √2, (x 2 - x 3) / √2] := by
    ext i
    fin_cases i <;> simp [Matrix.toLpLin_apply, Q0, dotProduct, Fin.sum_univ_four] <;> ring
  have hinv (x : E4) : Matrix.toEuclideanLin Q0 (Matrix.toEuclideanLin Q0 x) = x := by
    rw [hq (Matrix.toEuclideanLin Q0 x), hq x]
    ext i
    fin_cases i <;> simp <;> field_simp <;> rw [h2] <;> ring
  have hnorm (x : E4) : ‖Matrix.toEuclideanLin Q0 x‖ = ‖x‖ := by
    rw [hq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    simp only [Matrix.cons_val, div_pow, h2]
    ring
  refine ⟨IsometryEquiv.mk' (Matrix.toEuclideanLin Q0) (Matrix.toEuclideanLin Q0) hinv
    (AddMonoidHomClass.isometry_of_norm _ hnorm), fun a x => map_smul (Matrix.toEuclideanLin Q0) a x, hinv,
    eq_1_2_Q0_orthogonal_image_proof.2⟩

/-- **Theorems 1.2 and 1.3 and Corollary 1.6 (repulsive case)**, with one common choice of the constants.
Given `LiLocalCount`: there are absolute constants such that the coercive pressure inequality (1.10) holds for the class
`𝒱(η, (4K)⁻¹, K, δ₀)`, the class contains all Gaussians `e^{-a r²}` with `a ≥ a₀` and all Riesz potentials `r^{-s}` with
`s ≥ s₀`, and for every `V` of the class:
(1) every rigid motion of `H` has density `1/8` and energy `E_*`, the least lower (upper) energy among all locally finite sets of lower (upper)
density at least `1/8`;
(2) every periodic set of density `1/8` and energy `E_*` is a rigid motion of `H`;
(3) every translation-invariant simple point process of intensity `1/8` has Palm energy at least `E_*`, and with
equality it is almost surely a rigid motion of `H`;
and `H` is strictly stable under finite rearrangements with chemical potential `E_* + 8 P`. -/
theorem theorems_1_2_and_1_3_proof (hLi : LiLocalCount) :
    ∃ (L K τ : ℝ) (J : ℕ) (η δ0 c : ℝ), 0 < L ∧ 2 ≤ K ∧ 0 < τ ∧ 2 ≤ J ∧ (0 < η ∧ η < 1 / 10) ∧
      (0 < δ0 ∧ δ0 < 1 / 10) ∧ 0 < c ∧
      CoercivePressure L K τ J η δ0 c ∧
      (∃ a0 s0 : ℝ, (∀ a : ℝ, a0 ≤ a → SteepClass η (1 / (4 * K)) K δ0 fun r => Real.exp (-a * r ^ 2)) ∧
        ∀ s : ℝ, s0 ≤ s → SteepClass η (1 / (4 * K)) K δ0 fun r => r ^ (-s)) ∧
      ∀ V : ℝ → ℝ, SteepClass η (1 / (4 * K)) K δ0 V →
        IsGroundState V (1 / 8) (ENNReal.ofReal (Estar V)) H ∧
          IsPeriodicallyUnique V (1 / 8) (ENNReal.ofReal (Estar V)) H ∧
            IsStationaryRigid V (1 / 8) (ENNReal.ofReal (Estar V)) H ∧
              StrictlyStable V H (Estar V + 8 * Ppress V) := by
  obtain ⟨L, K, τ, J, η, δ0, c, hL, hK, hτ, hJ, hη, hδ, hc, hpress⟩ :=
    coercive_pressure hLi
  refine ⟨L, K, τ, J, η, δ0, c, hL, hK, hτ, hJ, hη, hδ, hc, hpress,
    lemma_1_1_gaussian_riesz η K δ0 hη hK hδ, ?_⟩
  intro V hV
  obtain ⟨κ, hκ, hW⟩ :=
    windowCoercive_steep L K τ J η δ0 c hL hτ hη hc hpress V hV
  have hratio := sec1_1_P_div_D η (1 / (4 * K)) K δ0 V hδ hV
  have hP : 0 ≤ Ppress V := le_trans hratio.1.le hratio.2.1
  have hpos : ∀ r : ℝ, 0 < r → 0 ≤ V r :=
    fun r hr => (hV.pos r hr).le
  have he : 0 ≤ Estar V := by
    unfold Estar
    exact tsum_nonneg fun v => hpos _ (norm_pos_iff.mpr v.2.2)
  have hd := latticeDecay_steep η (1 / (4 * K)) K δ0 V hV
  have hweak := assembly_weakPressure hκ.le hW
  refine ⟨ground_state_H η (1 / (4 * K)) K δ0 V hV hweak, ?_, ?_, ?_⟩
  · intro Λ hΛ hdens henergy
    obtain ⟨b, F, hperiod⟩ := hΛ
    have hper :=
      periodic_of_windowCoercive hLi V (Ppress V) (Estar V) κ hκ hP
        hW hd Λ b F hperiod (Or.inr hdens)
    apply hper.2.2
    have hEq :
        ENNReal.ofReal (periodEnergy V Λ F) = ENNReal.ofReal (Estar V) := by
      rw [← lowerEnergy_periodic V hpos hd Λ b F hperiod]
      exact henergy
    have hnonneg : 0 ≤ periodEnergy V Λ F := he.trans hper.2.1
    simpa only [ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_ofReal he] using
      congrArg ENNReal.toReal hEq
  · exact stationary_of_windowCoercive hLi V (Ppress V) (Estar V) κ hκ hP
      hW hpos hV.contDiffOn.continuousOn he
  · exact stable_of_windowCoercive hLi V (Ppress V) (Estar V) κ hκ hP
      hW hd rfl

/-- **Theorem 1.3 for the Gaussian core model at low density.** Given `LiLocalCount`: there is `ρ₀ > 0` such that for `V(r) = e^{-π r²}` and every
density `ρ ∈ (0, ρ₀]` the scaled root lattice `(2ρ)^{-1/4} D₄`, of density `ρ`, has the least lower (upper) energy among all
locally finite sets of lower (upper) density at least `ρ`. Up to rigid motions it is the only periodic set of density `ρ` with this energy, and
a stationary point process of intensity `ρ` with this energy is almost surely a rigid motion of it. -/
theorem theorem_1_3_gaussian_proof (hLi : LiLocalCount) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 → ∃ E : ℝ≥0∞, E < ⊤ ∧
      IsGroundState (fun r => Real.exp (-π * r ^ 2)) (ENNReal.ofReal ρ) E
          ((fun x : E4 => (2 * ρ) ^ (-(1 / 4 : ℝ)) • x) '' D4) ∧
        IsPeriodicallyUnique (fun r => Real.exp (-π * r ^ 2)) (ENNReal.ofReal ρ) E
          ((fun x : E4 => (2 * ρ) ^ (-(1 / 4 : ℝ)) • x) '' D4) ∧
        IsStationaryRigid (fun r => Real.exp (-π * r ^ 2)) (ENNReal.ofReal ρ) E
          ((fun x : E4 => (2 * ρ) ^ (-(1 / 4 : ℝ)) • x) '' D4) := by
  obtain ⟨L, K, τ, J, η, δ0, c, -, -, -, -, -, -, -, -, ⟨a0, s0, hgauss, -⟩, hmain⟩ :=
    theorems_1_2_and_1_3_proof hLi
  set A : ℝ := max a0 1 with hA
  have hA0 : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / 8 * (π / A) ^ 2, by positivity, ?_⟩
  intro ρ hρ hle
  set t : ℝ := (8 * ρ) ^ (-(1 / 4 : ℝ)) with htdef
  have h8 : 0 < 8 * ρ := by positivity
  have ht : 0 < t := Real.rpow_pos_of_pos h8 _
  have ht4 : t ^ 4 = (8 * ρ)⁻¹ := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul h8.le, ← Real.rpow_neg_one]
    norm_num
  have ha : a0 ≤ π * t ^ 2 := by
    have h1 : (A / π) ^ 2 ≤ (t ^ 2) ^ 2 := by
      have h2 : 8 * ρ ≤ (π / A) ^ 2 := by linarith
      calc (A / π) ^ 2 = ((π / A) ^ 2)⁻¹ := by rw [← inv_pow, inv_div]
        _ ≤ (8 * ρ)⁻¹ := inv_anti₀ h8 h2
        _ = (t ^ 2) ^ 2 := by rw [← ht4]; ring
    have h3 : A / π ≤ t ^ 2 := le_of_sq_le_sq h1 (by positivity)
    rw [div_le_iff₀ Real.pi_pos] at h3
    linarith [le_max_left a0 1]
  have hV : (fun r : ℝ => Real.exp (-(π * t ^ 2) * r ^ 2)) = fun r => Real.exp (-π * (t * r) ^ 2) := by
    funext r
    congr 1
    ring
  obtain ⟨h1, h2, h3, -⟩ := hmain _ (hgauss _ ha)
  have hE : ENNReal.ofReal (Estar fun r : ℝ => Real.exp (-(π * t ^ 2) * r ^ 2)) < ⊤ := ENNReal.ofReal_lt_top
  generalize ENNReal.ofReal (Estar fun r : ℝ => Real.exp (-(π * t ^ 2) * r ^ 2)) = E at h1 h2 h3 hE
  rw [hV] at h1 h2 h3
  obtain ⟨f, hfs, hff, hfH⟩ := assembly_Q0
  have hu : (2 * ρ) ^ (-(1 / 4 : ℝ)) = t * √2 := by
    have h4 : (4 : ℝ) ^ (-(1 / 4 : ℝ)) * √2 = 1 := by
      rw [Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      norm_num
    rw [htdef, show 8 * ρ = 4 * (2 * ρ) by ring, Real.mul_rpow (x := 4) (y := 2 * ρ) (by norm_num) (by positivity),
      mul_right_comm, h4, one_mul]
  have hset : ((fun x : E4 => (2 * ρ) ^ (-(1 / 4 : ℝ)) • x) '' D4) = f '' ((fun x : E4 => t • x) '' H) := by
    rw [← hfH, Set.image_image, Set.image_image]
    refine Set.image_congr fun x _ => ?_
    change (2 * ρ) ^ (-(1 / 4 : ℝ)) • x = f (t • f (√2 • x))
    rw [hfs, hff, smul_smul, hu]
  have hdens : (1 / 8 : ℝ≥0∞) / ENNReal.ofReal (t ^ 4) = ENNReal.ofReal ρ := by
    rw [show (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
      ← ENNReal.ofReal_div_of_pos (by positivity), ht4]
    congr 1
    field_simp
  obtain ⟨p1, p2⟩ := properties_scale (fun r => Real.exp (-π * r ^ 2)) t ht (1 / 8) E H
  have p3 := stationary_scale (fun r => Real.exp (-π * r ^ 2)) (Continuous.continuousOn (by fun_prop)) t ht (1 / 8) E
    (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)) hE.ne H
  rw [hdens] at p1 p2 p3
  obtain ⟨q1, q2, q3⟩ :=
    properties_isometry (fun r => Real.exp (-π * r ^ 2)) f (ENNReal.ofReal ρ) E ((fun x : E4 => t • x) '' H)
  rw [hset]
  exact ⟨E, hE, q1 (p1 h1), q2 (p2 h2), q3 (p3 h3)⟩

/-- Given `LiLocalCount`: for all large `s` the pressure inequality without its coercive term holds for `r^{-s}`. -/
theorem riesz_weakPressure (hLi : LiLocalCount) :
    ∃ s0 : ℝ, 4 < s0 ∧ ∀ s : ℝ, s0 ≤ s → WeakPressure fun r => r ^ (-s) := by
  obtain ⟨L, K, τ, J, η, δ0, c, hL, hK, hτ, hJ, hη, hδ, hc, hpress⟩ :=
    coercive_pressure hLi
  obtain ⟨a0, s0, hGauss, hRiesz⟩ :=
    lemma_1_1_gaussian_riesz η K δ0 hη hK hδ
  refine ⟨max s0 5,
    lt_of_lt_of_le (by norm_num : (4 : ℝ) < 5) (le_max_right s0 5), ?_⟩
  intro s hs
  have hV := hRiesz s ((le_max_left s0 5).trans hs)
  obtain ⟨κ, hκ, hW⟩ :=
    windowCoercive_steep L K τ J η δ0 c hL hτ hη hc hpress
      (fun r => r ^ (-s)) hV
  exact assembly_weakPressure hκ.le hW

/-- **Theorem 1.4 (1).** Given `LiLocalCount`: there is `s₀` such that for all `s ≥ s₀` the limit of `ℰ_s([0,1]⁴; N) / N^{1+s/4}` is
`2^{s/4} ζ_{D₄}(s)`, and there is `C_s` with
`-C_s N^{-1/4} ≤ ℰ_s([0,1]⁴; N) / N^{1+s/4} - 2^{s/4} ζ_{D₄}(s) ≤ -c_s N^{-1/4}` for all `N ≥ 2`, where
`c_s = 2^{-(s+3)/4}`. -/
theorem theorem_1_4_cube_proof (hLi : LiLocalCount) :
    ∃ s0 : ℝ, 4 < s0 ∧ ∀ s : ℝ, s0 ≤ s →
      Tendsto (fun N : ℕ => minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4)) atTop (nhds (2 ^ (s / 4) * zetaD4 s)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      -C * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4) - 2 ^ (s / 4) * zetaD4 s ∧
        minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4) - 2 ^ (s / 4) * zetaD4 s ≤
          -(2 : ℝ) ^ (-(s + 3) / 4) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨s0, hs0, hall⟩ := riesz_weakPressure hLi
  refine ⟨s0, hs0, ?_⟩
  intro s hs
  have hs4 : 4 < s := hs0.trans_le hs
  have hweak := hall s hs
  obtain ⟨C, hC, hlower⟩ :=
    theorem_1_4_1_lower_of_weakPressure s hs4 hweak
  refine ⟨theorem_1_4_1_limit_of_weakPressure s hs4 hweak, C, hC, ?_⟩
  intro N hN
  exact ⟨hlower N hN, theorem_1_4_1_upper s hs4 N hN⟩

/-- **Theorem 1.4 (2).** Given `LiLocalCount`: there is `s₀` such that for all `s ≥ s₀`, every compact 4-rectifiable
set `A ⊂ ℝ^n`, `n ≥ 4`, and every CPD-weight `w`:
`ℰ_s^w(A; N) / N^{1+s/4} → 2^{s/4} ζ_{D₄}(s) / (∫_A w(x,x)^{-4/s} dℋ⁴)^{s/4}`. For `w = 1` the integral is `ℋ⁴(A)`. -/
theorem theorem_1_4_rectifiable_proof (hLi : LiLocalCount) :
    ∃ s0 : ℝ, 4 < s0 ∧ ∀ s : ℝ, s0 ≤ s → ∀ n : ℕ, 4 ≤ n → ∀ A : Set (En n), IsCompactRectifiable A →
      Tendsto (fun N : ℕ => minWeightedRiesz s (fun _ _ => 1) A N / (N : ℝ≥0∞) ^ (1 + s / 4)) atTop
          (nhds (ENNReal.ofReal (2 ^ (s / 4) * zetaD4 s) /
            Measure.euclideanHausdorffMeasure 4 A ^ (s / 4))) ∧
        ∀ w : En n → En n → ℝ≥0∞, IsCPDWeight A w →
          Tendsto (fun N : ℕ => minWeightedRiesz s w A N / (N : ℝ≥0∞) ^ (1 + s / 4)) atTop
            (nhds (ENNReal.ofReal (2 ^ (s / 4) * zetaD4 s) / weightedHausdorff s w A ^ (s / 4))) := by
  obtain ⟨s0, hs0, hweak⟩ := riesz_weakPressure hLi
  exact ⟨s0, hs0, fun s hs _ _ A hA => rectifiable_of_weakPressure s (hs0.trans_le hs) (hweak s hs) A hA⟩

/-- **Theorem 1.5 (1), an energy law.** Given `LiLocalCount`: there is `s₁` such that for all `s ≥ s₁` there are `0 < c_s ≤ C_s` with
`N e_s + c_s N^{3/4} ≤ inf_{|X| = N} ∑_{x ≠ y} U_s(|x - y|) ≤ N e_s + C_s N^{3/4}` for all `N ≥ 2`. The first clause
says that the infimum is over a set of numbers that is bounded below. -/
theorem theorem_1_5_surface_proof (hLi : LiLocalCount) :
    ∃ s1 : ℝ, 4 < s1 ∧ ∀ s : ℝ, s1 ≤ s → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      (∀ X : Finset E4, X.card = N → ljMin s N ≤ pairEnergy (ljPot s) X) ∧
        N * ljEnergy s + c * (N : ℝ) ^ (3 / 4 : ℝ) ≤ ljMin s N ∧
          ljMin s N ≤ N * ljEnergy s + C * (N : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨δ, c, h₀, C₀, s1, hδ, hc, hh₀, hC₀, hs1, hcoercive⟩ :=
    coercive_lj hLi
  obtain ⟨Cs, hCs, hsurface⟩ := surface_count
  refine ⟨max s1 6, lt_of_lt_of_le hs1 (le_max_left s1 6), ?_⟩
  intro s hs
  have hs5 : 5 < s :=
    lt_of_lt_of_le (by norm_num : (5 : ℝ) < 6)
      ((le_max_right s1 6).trans hs)
  have hscale : 0 < ljScale s := LJUpperAux.ljScale_pos hs5
  have hden : 0 < 1 + Cs ^ (3 / 4 : ℝ) := by positivity
  let c' : ℝ := c / (1 + Cs ^ (3 / 4 : ℝ))
  have hc' : 0 < c' := div_pos hc hden
  have hlower : ∀ X : Finset E4,
      (X.card : ℝ) * ljEnergy s + c' * (X.card : ℝ) ^ (3 / 4 : ℝ) ≤
        pairEnergy (ljPot s) X := by
    intro X
    let Y : Finset E4 := X.image (fun x : E4 => (ljScale s)⁻¹ • x)
    have hinj : Function.Injective (fun x : E4 => (ljScale s)⁻¹ • x) := by
      intro x y h
      have h' := congrArg (fun z : E4 => ljScale s • z) h
      simpa only [smul_smul, mul_inv_cancel₀ hscale.ne', one_smul] using h'
    have hcard : Y.card = X.card :=
      Finset.card_image_of_injective X hinj
    have henergy : pairEnergy (ljW s) Y = pairEnergy (ljPot s) X := by
      change pairEnergy (ljW s)
        (X.image (fun x : E4 => (ljScale s)⁻¹ • x)) = _
      rw [assembly_pairEnergy_image (ljW s) (ljScale s)⁻¹
        (inv_pos.mpr hscale) X]
      congr 1
      funext r
      change ljPot s (ljScale s * ((ljScale s)⁻¹ * r)) = ljPot s r
      rw [← mul_assoc, mul_inv_cancel₀ hscale.ne', one_mul]
    obtain ⟨Z, G, hZY, hGZ, hsep, hcrystal, hframes, hbound⟩ :=
      hcoercive s ((le_max_left s1 6).trans hs) Y
    have hcount :
        (Z.card : ℝ) ≤ Cs * ((Z \ G).card : ℝ) ^ (4 / 3 : ℝ) := by
      apply hsurface Z (Z \ G) Finset.sdiff_subset hcrystal.sep
      intro p hp hnot
      have hpG : p ∈ G := by
        by_contra h
        exact hnot (Finset.mem_sdiff.mpr ⟨hp, h⟩)
      exact (hframes p hpG).2
    have hsize := assembly_surface_card Y Z G Cs hCs hZY hcount
    rw [hcard] at hsize hbound
    rw [henergy] at hbound
    have hpay :
        c' * (X.card : ℝ) ^ (3 / 4 : ℝ) ≤
          c * (((Y \ Z).card : ℝ) + (Z \ G).card + strainSq Z G) := by
      calc
        _ ≤ c' * ((1 + Cs ^ (3 / 4 : ℝ)) *
            (((Y \ Z).card : ℝ) + (Z \ G).card + strainSq Z G)) :=
          mul_le_mul_of_nonneg_left hsize hc'.le
        _ = _ := by
          dsimp only [c']
          rw [← mul_assoc, div_mul_cancel₀ _ hden.ne']
    exact (add_le_add (le_refl ((X.card : ℝ) * ljEnergy s)) hpay).trans hbound
  obtain ⟨Cupper, hupper⟩ := theorem_1_5_1_upper s hs5
  refine ⟨c', max c' Cupper, hc', le_max_left _ _, ?_⟩
  intro N hN
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    exact csInf_le (LJUpperAux.ljMin_bddBelow s N) ⟨X, hX, rfl⟩
  · unfold ljMin
    refine le_csInf (assembly_lj_energySet_nonempty s N) ?_
    rintro e ⟨X, hX, rfl⟩
    simpa only [hX] using hlower X
  · calc
      ljMin s N ≤ (N : ℝ) * ljEnergy s +
          Cupper * (N : ℝ) ^ (3 / 4 : ℝ) := hupper N hN
      _ ≤ (N : ℝ) * ljEnergy s +
          max c' Cupper * (N : ℝ) ^ (3 / 4 : ℝ) := by
        have hmul :
            Cupper * (N : ℝ) ^ (3 / 4 : ℝ) ≤
              max c' Cupper * (N : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right c' Cupper)
            (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        exact add_le_add (le_refl ((N : ℝ) * ljEnergy s)) hmul

/-- **Theorem 1.5 (2).** Given `LiLocalCount`: there is `s₁` such that for all `s ≥ s₁`, among all nonempty periodic sets the least ordered `U_s`-energy per
particle is `e_s`, and it is attained exactly by the rigid motions of `λ_s H`. -/
theorem theorem_1_5_periodic_proof (hLi : LiLocalCount) :
    ∃ s1 : ℝ, 4 < s1 ∧ ∀ s : ℝ, s1 ≤ s →
      IsPeriodicSet ((fun x : E4 => ljScale s • x) '' H) ∧
        ∀ (Λ : Set E4) (b : Module.Basis (Fin 4) ℝ E4) (F : Finset E4), IsPeriodicWith Λ b F →
          (∀ a ∈ F, Summable fun y : {y : E4 // y ∈ Λ ∧ y ≠ a} => |ljPot s ‖(y : E4) - a‖|) ∧
          ljEnergy s ≤ periodEnergy (ljPot s) Λ F ∧
            (periodEnergy (ljPot s) Λ F = ljEnergy s ↔
              ∃ f : E4 ≃ᵢ E4, Λ = f '' ((fun x : E4 => ljScale s • x) '' H)) := by
  obtain ⟨s1, hs1, hwindow⟩ := windowCoercive_lj hLi
  refine ⟨max s1 6, lt_of_lt_of_le hs1 (le_max_left s1 6), ?_⟩
  intro s hs
  have hs5 : 5 < s :=
    lt_of_lt_of_le (by norm_num : (5 : ℝ) < 6) ((le_max_right s1 6).trans hs)
  have hs4 : 4 < s := lt_trans (by norm_num : (4 : ℝ) < 5) hs5
  obtain ⟨κ, hκ, hW⟩ := hwindow s ((le_max_left s1 6).trans hs)
  have ht : 0 < ljScale s := LJUpperAux.ljScale_pos hs5
  have he : ∑' v : Hnz, ljW s ‖(v : E4)‖ = ljEnergy s :=
    ((sec7_lj_params s hs4).2.2.2 (ljScale s) ht).2.mpr rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨b', h, -⟩ := periodic_scale (ljPot s) (ljScale s) ht H _ _ H_periodic
    exact ⟨b', _, h⟩
  intro Λ b F hΛ
  generalize hteq : ljScale s = t at *
  have hti : 0 < t⁻¹ := inv_pos.mpr ht
  obtain ⟨b', hΛ', -⟩ := periodic_scale (ljPot s) t⁻¹ hti Λ b F hΛ
  have hback : (fun x : E4 => t • x) '' ((fun x : E4 => t⁻¹ • x) '' Λ) = Λ := by
    rw [Set.image_image]
    simp only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, Set.image_id']
  have hbackF : (F.image fun x : E4 => t⁻¹ • x).image (fun x : E4 => t • x) = F := by
    rw [Finset.image_image]
    ext x
    simp only [Finset.mem_image, Function.comp_apply, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
      exists_eq_right]
  obtain ⟨b'', -, hen⟩ := periodic_scale (ljPot s) t ht _ b' _ hΛ'
  rw [hback, hbackF] at hen
  have hWt : (fun r => ljPot s (t * r)) = ljW s := by
    funext r
    rw [ljW, hteq]
  rw [hWt] at hen
  obtain ⟨hsum, hle, heq⟩ := periodic_of_windowCoercive hLi (ljW s) 0 (ljEnergy s) κ hκ le_rfl hW
    (latticeDecay_lj s hs5) _ b' _ hΛ' (Or.inl rfl)
  refine ⟨?_, by rw [hen]; exact hle, ?_, ?_⟩
  · intro a ha
    have h := hsum (t⁻¹ • a) (Finset.mem_image_of_mem _ ha)
    let φ : {y : E4 // y ∈ Λ ∧ y ≠ a} →
        {y : E4 // y ∈ (fun x : E4 => t⁻¹ • x) '' Λ ∧ y ≠ t⁻¹ • a} :=
      fun y => ⟨t⁻¹ • (y : E4), ⟨y, y.2.1, rfl⟩, fun hy => y.2.2 (smul_right_injective E4 hti.ne' hy)⟩
    have hφ : Function.Injective φ := by
      intro y z hyz
      exact Subtype.ext (smul_right_injective E4 hti.ne' (congrArg Subtype.val hyz))
    refine (h.comp_injective hφ).congr fun y => ?_
    change |ljW s ‖t⁻¹ • (y : E4) - t⁻¹ • a‖| = |ljPot s ‖(y : E4) - a‖|
    rw [← hWt, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hti]
    beta_reduce
    rw [mul_inv_cancel_left₀ ht.ne']
  · intro h
    obtain ⟨f, hf⟩ := heq (hen ▸ h)
    obtain ⟨g, hg⟩ := assembly_conjugate t ht f
    refine ⟨g, ?_⟩
    rw [← hback, hf, Set.image_image, Set.image_image]
    simp only [hg]
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := assembly_conjugate t⁻¹ hti f
    have hset : (fun x : E4 => t⁻¹ • x) '' Λ = g '' H := by
      rw [hf, Set.image_image, Set.image_image]
      refine Set.image_congr fun x _ => ?_
      rw [← hg, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [hen, hset, ← he]
    refine assembly_energy_rigid (ljW s) g _ (hΛ.nonempty.image _) fun a ha => ?_
    rw [← hset, hΛ'.eq]
    exact ⟨a, ha, by rw [sub_self]; exact Submodule.zero_mem _⟩

/-- **Corollary 1.6, Lennard–Jones case.** Given `LiLocalCount`: there is `s₁` such that for all `s ≥ s₁` the lattice `λ_s H` is strictly stable
under finite rearrangements for `U_s`, with chemical potential `e_s`. -/
theorem corollary_1_6_lennard_jones_proof (hLi : LiLocalCount) :
    ∃ s1 : ℝ, 4 < s1 ∧ ∀ s : ℝ, s1 ≤ s →
      StrictlyStable (ljPot s) ((fun x : E4 => ljScale s • x) '' H) (ljEnergy s) := by
  obtain ⟨s1, hs1, hwindow⟩ := windowCoercive_lj hLi
  refine ⟨max s1 6, lt_of_lt_of_le hs1 (le_max_left s1 6), ?_⟩
  intro s hs
  have hs5 : 5 < s :=
    lt_of_lt_of_le (by norm_num : (5 : ℝ) < 6)
      ((le_max_right s1 6).trans hs)
  have hs4 : 4 < s := lt_trans (by norm_num : (4 : ℝ) < 5) hs5
  obtain ⟨κ, hκ, hW⟩ := hwindow s ((le_max_left s1 6).trans hs)
  have hscale : 0 < ljScale s := LJUpperAux.ljScale_pos hs5
  have hparams := sec7_lj_params s hs4
  have he : ∑' v : Hnz, ljW s ‖(v : E4)‖ = ljEnergy s :=
    (hparams.2.2.2 (ljScale s) hscale).2.mpr rfl
  have hstable :=
    stable_of_windowCoercive hLi (ljW s) 0 (ljEnergy s) κ hκ
      (by norm_num) hW (latticeDecay_lj s hs5) he
  have hstable' : StrictlyStable (ljW s) H (ljEnergy s) := by
    simpa only [mul_zero, add_zero] using hstable
  exact stable_scale (ljPot s) (ljScale s) hscale H (ljEnergy s) hstable'

end D4Crystallization
