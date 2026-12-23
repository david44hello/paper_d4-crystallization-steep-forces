-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter

/-! ## Common facts on `H ∖ 0` -/

private lemma Hnz_spec (v : Hnz) : (v : E4) ∈ H ∧ (v : E4) ≠ 0 := v.2

private lemma Hnz_norm_pos (v : Hnz) : 0 < ‖(v : E4)‖ :=
  norm_pos_iff.mpr (Hnz_spec v).2

/-! ## Lemma 2.1 (greedy pruning) -/

/-- A steep potential is strictly decreasing on `(0, ∞)`. -/
private lemma steep_strictAntiOn {η u0 K δ0 : ℝ} {V : ℝ → ℝ} (hV : SteepClass η u0 K δ0 V) :
    StrictAntiOn V (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) hV.contDiffOn.continuousOn
    (fun x hx => hV.deriv_neg x (by rw [interior_Ioi] at hx; exact hx))

/-- The pressure `P` of a steep potential is nonnegative. -/
private lemma steep_Ppress_nonneg {η u0 K δ0 : ℝ} {V : ℝ → ℝ} (hV : SteepClass η u0 K δ0 V) :
    0 ≤ Ppress V := by
  have h : ∑' v : Hnz, ‖(v : E4)‖ * deriv V ‖(v : E4)‖ ≤ 0 :=
    tsum_nonpos fun v => mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
      (hV.deriv_neg _ (Hnz_norm_pos v)).le
  unfold Ppress
  linarith

/-- The union of balls over `X` has at least the volume of the union over `Z ⊆ X`. -/
private lemma unionVolume_mono {X Z : Finset E4} (h : Z ⊆ X) : unionVolume Z ≤ unionVolume X := by
  unfold unionVolume
  apply ENNReal.toReal_mono
  · exact (measure_biUnion_lt_top (s := (X : Set E4)) X.finite_toSet
      (fun x _ => measure_ball_lt_top)).ne
  · apply measure_mono
    intro p hp
    simp only [Set.mem_iUnion] at hp ⊢
    obtain ⟨z, hz, hp⟩ := hp
    exact ⟨z, h hz, hp⟩

/-- (2.2): the pair energy of `X` exceeds that of `Z` by at least `2 m V(d)`. -/
private lemma pairEnergy_prune {V : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hpos : ∀ r : ℝ, 0 < r → 0 < V r) (hanti : StrictAntiOn V (Set.Ioi 0))
    (X Z : Finset E4) (hZ : MaximalSeparated d X Z) :
    pairEnergy V Z + 2 * ((X \ Z).card : ℝ) * V d ≤ pairEnergy V X := by
  obtain ⟨hZX, -, hwit⟩ := hZ
  have hnn : ∀ x y : E4, x ≠ y → 0 ≤ V ‖x - y‖ := fun x y hxy =>
    (hpos _ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))).le
  have hmono : ∀ x y : E4, x ≠ y → ‖x - y‖ < d → V d ≤ V ‖x - y‖ := fun x y hxy hlt =>
    (hanti (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) hd hlt).le
  -- the row of a deleted point carries its pair with the witness
  have hrow : ∀ x ∈ X \ Z, V d ≤ ∑ y ∈ X.erase x, V ‖x - y‖ := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨z, hz, hlt⟩ := hwit x hx.1 hx.2
    have hxz : x ≠ z := fun h => hx.2 (by rw [h]; exact hz)
    calc V d ≤ V ‖x - z‖ := hmono x z hxz hlt
      _ ≤ ∑ y ∈ X.erase x, V ‖x - y‖ :=
        Finset.single_le_sum (f := fun y => V ‖x - y‖)
          (fun y hy => hnn x y (Finset.ne_of_mem_erase hy).symm)
          (Finset.mem_erase.mpr ⟨hxz.symm, hZX hz⟩)
  -- the column over `Z` of a deleted point carries the reversed pair
  have hcol : ∀ y ∈ X \ Z, V d ≤ ∑ x ∈ Z, V ‖x - y‖ := by
    intro y hy
    rw [Finset.mem_sdiff] at hy
    obtain ⟨z, hz, hlt⟩ := hwit y hy.1 hy.2
    have hzy : z ≠ y := fun h => hy.2 (by rw [← h]; exact hz)
    calc V d ≤ V ‖z - y‖ := hmono z y hzy (by rwa [norm_sub_rev])
      _ ≤ ∑ x ∈ Z, V ‖x - y‖ :=
        Finset.single_le_sum (f := fun x => V ‖x - y‖)
          (fun x hx => hnn x y (fun h => hy.2 (by rw [← h]; exact hx))) hz
  -- the row of a kept point splits into its `Z`-part and its deleted part
  have hsplit : ∀ x ∈ Z, ∑ y ∈ Z.erase x, V ‖x - y‖ + ∑ y ∈ X \ Z, V ‖x - y‖ =
      ∑ y ∈ X.erase x, V ‖x - y‖ := by
    intro x hx
    have hdisj : Disjoint (Z.erase x) (X \ Z) :=
      Finset.disjoint_of_subset_left (Finset.erase_subset x Z) Finset.disjoint_sdiff
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext y
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro (⟨hne, hy⟩ | ⟨hy, hyZ⟩)
      · exact ⟨hne, hZX hy⟩
      · exact ⟨fun h => hyZ (by rw [h]; exact hx), hy⟩
    · rintro ⟨hne, hy⟩
      by_cases hyZ : y ∈ Z
      · exact Or.inl ⟨hne, hyZ⟩
      · exact Or.inr ⟨hy, hyZ⟩
  have hX : pairEnergy V X = ∑ x ∈ X \ Z, ∑ y ∈ X.erase x, V ‖x - y‖ +
      ∑ x ∈ Z, ∑ y ∈ X.erase x, V ‖x - y‖ := by
    rw [pairEnergy]
    exact (Finset.sum_sdiff hZX).symm
  have hZrows : ∑ x ∈ Z, ∑ y ∈ X.erase x, V ‖x - y‖ =
      pairEnergy V Z + ∑ y ∈ X \ Z, ∑ x ∈ Z, V ‖x - y‖ := by
    rw [Finset.sum_comm (s := X \ Z) (t := Z), pairEnergy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x hx => (hsplit x hx).symm)
  have hA : ((X \ Z).card : ℝ) * V d ≤ ∑ x ∈ X \ Z, ∑ y ∈ X.erase x, V ‖x - y‖ := by
    have h := Finset.sum_le_sum hrow
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have hB : ((X \ Z).card : ℝ) * V d ≤ ∑ y ∈ X \ Z, ∑ x ∈ Z, V ‖x - y‖ := by
    have h := Finset.sum_le_sum hcol
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  rw [hX, hZrows]
  linarith

theorem lemma_2_1_pruning_proof (η u0 K δ0 : ℝ) (V : ℝ → ℝ) (hη : 0 < η)
    (hV : SteepClass η u0 K δ0 V) (X Z : Finset E4) (hZ : MaximalSeparated (2 / (1 + η)) X Z) :
    pressureLHS V Z - Z.card * Estar V + Dforce V * ((X.card : ℝ) - Z.card) ≤
      pressureLHS V X - X.card * Estar V := by
  have hd : (0 : ℝ) < 2 / (1 + η) := by positivity
  have hpair := pairEnergy_prune hd hV.pos (steep_strictAntiOn hV) X Z hZ
  have hvol := unionVolume_mono hZ.1
  have hP := steep_Ppress_nonneg hV
  have hcard : (X.card : ℝ) = (X \ Z).card + Z.card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hZ.1).symm
  have hprune := hV.prune
  have hm : (0 : ℝ) ≤ (X \ Z).card := Nat.cast_nonneg _
  unfold pressureLHS
  rw [hcard]
  linarith [mul_nonneg hP (sub_nonneg.mpr hvol), mul_nonneg hm (sub_nonneg.mpr hprune)]

/-! ## §7: the Lennard–Jones lattice parameters -/

/-- The integer lattice `ℤ⁴ ⊂ ℝ⁴`, the `ℤ`-span of the standard basis. -/
private abbrev Lat : Submodule ℤ E4 :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)

private lemma H_mem_Lat {v : E4} (hv : v ∈ H) : v ∈ Lat := by
  refine ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.mem_span_iff_repr_mem ℤ v).mpr
    (fun i => ?_)
  rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  simp only [H, Set.mem_union, Set.mem_ofPred_eq] at hv
  rcases hv with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact Set.mem_range.mpr ⟨2 * z i, by rw [hz i]; simp⟩
  · exact Set.mem_range.mpr ⟨1 + 2 * z i, by rw [hz i]; simp⟩

/-- For `t > 4`, `∑_{v ∈ H ∖ 0} (2/|v|)^t` converges (comparison with `ℤ⁴`). -/
private lemma summable_Hnz_rpow {t : ℝ} (ht : 4 < t) :
    Summable (fun v : Hnz => (2 / ‖(v : E4)‖) ^ t) := by
  have hrank : Module.finrank ℤ Lat = 4 := by
    rw [ZLattice.rank ℝ Lat, finrank_euclideanSpace_fin]
  have hL : Summable fun z : Lat => ‖z‖ ^ (-t) :=
    ZLattice.summable_norm_rpow (L := Lat) (-t) (by rw [hrank]; push_cast; linarith)
  let emb : Hnz → Lat := fun v => ⟨(v : E4), H_mem_Lat (Hnz_spec v).1⟩
  have hinj : Function.Injective emb := by
    intro a b hab
    exact Subtype.ext (congrArg Subtype.val hab :)
  refine ((hL.comp_injective hinj).mul_left (2 ^ t)).congr (fun v => ?_)
  change (2 : ℝ) ^ t * ‖(v : E4)‖ ^ (-t) = (2 / ‖(v : E4)‖) ^ t
  rw [Real.div_rpow (by norm_num) (norm_nonneg _), Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]

/-- For `t > 4`, `A_t > 0`. -/
private lemma Asum_pos {t : ℝ} (ht : 4 < t) : 0 < Asum t := by
  have hp : (WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ)) : E4) ∈ Hnz := by
    simp only [Hnz, H, Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨Or.inr ⟨0, fun i => by simp⟩, fun h => ?_⟩
    have h0 := congrArg (fun x : E4 => x 0) h
    simp at h0
  exact (summable_Hnz_rpow ht).tsum_pos
    (fun v => Real.rpow_nonneg (div_nonneg zero_le_two (norm_nonneg _)) _) ⟨_, hp⟩
    (Real.rpow_pos_of_pos (div_pos two_pos (Hnz_norm_pos _)) _)

/-- `U_s(λ r) = y² (2/r)^{2s} - 2 y (2/r)^s` with `y = (2λ)^{-s}`. -/
private lemma ljPot_eq {s lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    ljPot s (lam * r) =
      ((2 * lam) ^ (-s)) ^ 2 * (2 / r) ^ (2 * s) - 2 * (2 * lam) ^ (-s) * (2 / r) ^ s := by
  have h2s : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos two_pos s).ne'
  have hls : lam ^ s ≠ 0 := (Real.rpow_pos_of_pos hlam s).ne'
  have hrs : r ^ s ≠ 0 := (Real.rpow_pos_of_pos hr s).ne'
  have key : (lam * r) ^ (-s) = (2 * lam) ^ (-s) * (2 / r) ^ s := by
    rw [Real.mul_rpow hlam.le hr.le, Real.mul_rpow (by norm_num) hlam.le,
      Real.div_rpow (by norm_num) hr.le, Real.rpow_neg hlam.le, Real.rpow_neg hr.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have key2 : (lam * r) ^ (-2 * s) = ((lam * r) ^ (-s)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have key3 : (2 / r) ^ (2 * s) = ((2 / r) ^ s) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  unfold ljPot
  rw [key2, key, key3]
  ring

/-- `∑_{v ∈ H ∖ 0} U_s(λ|v|) = A_{2s} y² - 2 A_s y` with `y = (2λ)^{-s}`. -/
private lemma lj_sum_eq {s lam : ℝ} (hs : 4 < s) (hlam : 0 < lam) :
    ∑' v : Hnz, ljPot s (lam * ‖(v : E4)‖) =
      Asum (2 * s) * ((2 * lam) ^ (-s)) ^ 2 - 2 * Asum s * (2 * lam) ^ (-s) := by
  have h1 := summable_Hnz_rpow hs
  have h2 := summable_Hnz_rpow (show 4 < 2 * s by linarith)
  calc ∑' v : Hnz, ljPot s (lam * ‖(v : E4)‖)
      = ∑' v : Hnz, (((2 * lam) ^ (-s)) ^ 2 * (2 / ‖(v : E4)‖) ^ (2 * s) -
          2 * (2 * lam) ^ (-s) * (2 / ‖(v : E4)‖) ^ s) :=
        tsum_congr fun v => ljPot_eq hlam (Hnz_norm_pos v)
    _ = Asum (2 * s) * ((2 * lam) ^ (-s)) ^ 2 - 2 * Asum s * (2 * lam) ^ (-s) := by
        rw [Summable.tsum_sub (h2.mul_left _) (h1.mul_left _), tsum_mul_left, tsum_mul_left]
        unfold Asum
        ring

/-- The quadratic `a y² - 2 b y` (`a > 0`) has minimum `-b²/a`, attained exactly at `y = b/a`. -/
private lemma quad_min {a b y : ℝ} (ha : 0 < a) :
    -(b ^ 2 / a) ≤ a * y ^ 2 - 2 * b * y ∧ (a * y ^ 2 - 2 * b * y = -(b ^ 2 / a) ↔ y = b / a) := by
  have key : a * y ^ 2 - 2 * b * y - -(b ^ 2 / a) = a * (y - b / a) ^ 2 := by
    field_simp
    ring
  have hnn : 0 ≤ a * (y - b / a) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  refine ⟨by linarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : a * (y - b / a) ^ 2 = 0 := by linarith
    have h1 := (mul_eq_zero.mp h0).resolve_left ha.ne'
    have h2 := (pow_eq_zero_iff two_ne_zero).mp h1
    linarith
  · subst h
    field_simp
    ring

theorem sec7_lj_params_proof (s : ℝ) (hs : 4 < s) :
    Summable (fun v : Hnz => (2 / ‖(v : E4)‖) ^ s) ∧ 0 < Asum s ∧ 0 < Asum (2 * s) ∧
      ∀ lam : ℝ, 0 < lam →
        ljEnergy s ≤ ∑' v : Hnz, ljPot s (lam * ‖(v : E4)‖) ∧
          (∑' v : Hnz, ljPot s (lam * ‖(v : E4)‖) = ljEnergy s ↔ lam = ljScale s) := by
  have hA1 := Asum_pos hs
  have hA2 := Asum_pos (show 4 < 2 * s by linarith)
  have hs0 : s ≠ 0 := by linarith
  have hscale_pos : 0 < 2 * ljScale s := by
    unfold ljScale
    have := Real.rpow_pos_of_pos (div_pos hA2 hA1) (1 / s)
    linarith
  have hscale : (2 * ljScale s) ^ (-s) = Asum s / Asum (2 * s) := by
    have h2 : 2 * ljScale s = (Asum (2 * s) / Asum s) ^ (1 / s) := by
      unfold ljScale
      ring
    rw [h2, ← Real.rpow_mul (div_pos hA2 hA1).le]
    have h3 : 1 / s * -s = -1 := by
      field_simp
    rw [h3, Real.rpow_neg_one, inv_div]
  refine ⟨summable_Hnz_rpow hs, hA1, hA2, fun lam hlam => ?_⟩
  have hq := quad_min (b := Asum s) (y := (2 * lam) ^ (-s)) hA2
  rw [lj_sum_eq hs hlam, ljEnergy]
  refine ⟨hq.1, hq.2.trans ?_⟩
  rw [← hscale]
  constructor
  · intro h
    have h' := Real.rpow_left_injOn (x := -s) (by linarith)
      (show (0 : ℝ) ≤ 2 * lam by positivity) (show (0 : ℝ) ≤ 2 * ljScale s from hscale_pos.le) h
    linarith
  · intro h
    rw [h]

end D4Crystallization
