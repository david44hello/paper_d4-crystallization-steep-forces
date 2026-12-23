-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Shells
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Tactic

/-!
# Volumes of polytopes depend on their half-spaces in a Lipschitz way
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

private lemma volume_difference_le_of_cover
    {k : ℕ} {A B : Set E4} (S : Fin k → Set E4)
    (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤)
    (hAB : A \ B ⊆ ⋃ i, S i) (hBA : B \ A ⊆ ⋃ i, S i)
    (t : ℝ) (ht : 0 ≤ t)
    (hS : ∀ i, volume (S i) ≤ ENNReal.ofReal t) :
    |(volume A).toReal - (volume B).toReal| ≤ (k : ℝ) * t := by
  classical
  let U : Set E4 := ⋃ i, S i
  have hU : volume U ≤ (k : ℝ≥0∞) * ENNReal.ofReal t := by
    calc
      volume U ≤ ∑' i : Fin k, volume (S i) := by
        dsimp [U]
        exact measure_iUnion_le S
      _ = ∑ i : Fin k, volume (S i) := tsum_fintype _
      _ ≤ ∑ _i : Fin k, ENNReal.ofReal t :=
        Finset.sum_le_sum fun i _ => hS i
      _ = (k : ℝ≥0∞) * ENNReal.ofReal t := by
        simp [nsmul_eq_mul]
  have hR : (k : ℝ≥0∞) * ENNReal.ofReal t ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hUfinite : volume U ≠ ⊤ := ne_top_of_le_ne_top hR hU
  have hUreal : (volume U).toReal ≤ (k : ℝ) * t := by
    have h := ENNReal.toReal_mono hR hU
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal ht] using h
  have hAB' : A ⊆ B ∪ U := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · exact Or.inr (hAB ⟨hx, hxB⟩)
  have hBA' : B ⊆ A ∪ U := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · exact Or.inr (hBA ⟨hx, hxA⟩)
  have hAle : volume A ≤ volume B + volume U :=
    (measure_mono hAB').trans (measure_union_le B U)
  have hBle : volume B ≤ volume A + volume U :=
    (measure_mono hBA').trans (measure_union_le A U)
  have ha := ENNReal.toReal_mono
    (show volume B + volume U ≠ ⊤ by simp [hB, hUfinite]) hAle
  have hb := ENNReal.toReal_mono
    (show volume A + volume U ≠ ⊤ by simp [hA, hUfinite]) hBle
  rw [ENNReal.toReal_add hB hUfinite] at ha
  rw [ENNReal.toReal_add hA hUfinite] at hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma bounded_halfspaces_volume_ne_top
    {k : ℕ} (ρ : ℝ) (n : Fin k → E4) (c : Fin k → ℝ) :
    volume {x : E4 | ‖x‖ ≤ ρ ∧ ∀ i, ⟪n i, x⟫_ℝ ≤ c i} ≠ ⊤ := by
  have hsub :
      {x : E4 | ‖x‖ ≤ ρ ∧ ∀ i, ⟪n i, x⟫_ℝ ≤ c i} ⊆
        Metric.closedBall (0 : E4) ρ := by
    intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1
  have hball : volume (Metric.closedBall (0 : E4) ρ) < ⊤ :=
    (isCompact_closedBall (0 : E4) ρ).measure_lt_top
  exact ne_top_of_le_ne_top hball.ne (measure_mono hsub)

private lemma halfspace_crossing_in_slab
    {ρ ε c c' : ℝ} {n n' x : E4}
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hx : ‖x‖ ≤ ρ)
    (hn : ‖n' - n‖ ≤ ε) (hc : |c' - c| ≤ ε)
    (hcross :
      (⟪n, x⟫_ℝ ≤ c ∧ c' < ⟪n', x⟫_ℝ) ∨
      (⟪n', x⟫_ℝ ≤ c' ∧ c < ⟪n, x⟫_ℝ)) :
    c - (ρ + 1) * ε ≤ ⟪n, x⟫_ℝ ∧
      ⟪n, x⟫_ℝ ≤ c + (ρ + 1) * ε := by
  have hinner : |⟪n', x⟫_ℝ - ⟪n, x⟫_ℝ| ≤ ρ * ε := by
    calc
      _ = |⟪n' - n, x⟫_ℝ| := by rw [inner_sub_left]
      _ ≤ ‖n' - n‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ ε * ρ := mul_le_mul hn hx (norm_nonneg _) hε
      _ = ρ * ε := mul_comm _ _
  have hd := abs_le.mp hinner
  have hcc := abs_le.mp hc
  have hδ : 0 ≤ (ρ + 1) * ε := mul_nonneg (by linarith) hε
  rcases hcross with hcross | hcross
  · constructor <;>
      nlinarith [hcross.1, hcross.2, hd.1, hd.2, hcc.1, hcc.2]
  · constructor <;>
      nlinarith [hcross.1, hcross.2, hd.1, hd.2, hcc.1, hcc.2]

private lemma halfspace_difference_cover
    {k : ℕ} {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (n n' : Fin k → E4) (c c' : Fin k → ℝ)
    (hn : ∀ i, ‖n' i - n i‖ ≤ ε)
    (hc : ∀ i, |c' i - c i| ≤ ε) :
    (({x : E4 | ‖x‖ ≤ ρ ∧ ∀ i, ⟪n' i, x⟫_ℝ ≤ c' i} \
        {x : E4 | ‖x‖ ≤ ρ ∧ ∀ i, ⟪n i, x⟫_ℝ ≤ c i}) ∪
      ({x : E4 | ‖x‖ ≤ ρ ∧ ∀ i, ⟪n i, x⟫_ℝ ≤ c i} \
        {x : E4 | ‖x‖ ≤ ρ ∧ ∀ i, ⟪n' i, x⟫_ℝ ≤ c' i})) ⊆
      ⋃ i : Fin k, {x : E4 | ‖x‖ ≤ ρ ∧
        c i - (ρ + 1) * ε ≤ ⟪n i, x⟫_ℝ ∧
        ⟪n i, x⟫_ℝ ≤ c i + (ρ + 1) * ε} := by
  classical
  intro x hx
  rcases hx with hx | hx
  · have hxρ : ‖x‖ ≤ ρ := hx.1.1
    have hnot : ¬ ∀ i, ⟪n i, x⟫_ℝ ≤ c i :=
      fun hall => hx.2 ⟨hxρ, hall⟩
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    refine Set.mem_iUnion.mpr ⟨i, hxρ, ?_⟩
    exact halfspace_crossing_in_slab hρ hε hxρ (hn i) (hc i)
      (Or.inr ⟨hx.1.2 i, lt_of_not_ge hi⟩)
  · have hxρ : ‖x‖ ≤ ρ := hx.1.1
    have hnot : ¬ ∀ i, ⟪n' i, x⟫_ℝ ≤ c' i :=
      fun hall => hx.2 ⟨hxρ, hall⟩
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    refine Set.mem_iUnion.mpr ⟨i, hxρ, ?_⟩
    exact halfspace_crossing_in_slab hρ hε hxρ (hn i) (hc i)
      (Or.inl ⟨hx.1.2 i, lt_of_not_ge hi⟩)

private lemma coordinate_abs_le_norm (x : E4) (i : Fin 4) :
    |x i| ≤ ‖x‖ := by
  have hsum : 0 ≤ ∑ j : Fin 4, ‖x j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsq : ‖x‖ ^ 2 = ∑ j : Fin 4, (x j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt hsum]
    simp only [Real.norm_eq_abs, sq_abs]
  have hi : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hsq]
    exact Finset.single_le_sum
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    (by simpa only [sq_abs] using hi)

private lemma volume_isometric_coordinate_slab_le
    (ρ : ℝ) (hρ : 0 ≤ ρ) (f : E4 ≃ₗᵢ[ℝ] E4)
    (a b : ℝ) (hab : a ≤ b) :
    volume {x : E4 | ‖x‖ ≤ ρ ∧ a ≤ (f x) 0 ∧ (f x) 0 ≤ b} ≤
      ENNReal.ofReal ((b - a) * (2 * ρ) ^ 3) := by
  classical
  let lo : Fin 4 → ℝ := fun i => if i = 0 then a else -ρ
  let hi : Fin 4 → ℝ := fun i => if i = 0 then b else ρ
  let g : E4 → (Fin 4 → ℝ) := fun x => WithLp.ofLp (f x)
  have hg : MeasurePreserving g volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 4)).comp f.measurePreserving
  have hmeasure :
      volume (g ⁻¹' Set.Icc lo hi) = volume (Set.Icc lo hi) := by
    calc
      _ = (Measure.map g volume) (Set.Icc lo hi) :=
        (Measure.map_apply hg.measurable measurableSet_Icc).symm
      _ = _ := by rw [hg.map_eq]
  have hsub :
      {x : E4 | ‖x‖ ≤ ρ ∧ a ≤ (f x) 0 ∧ (f x) 0 ≤ b} ⊆
        g ⁻¹' Set.Icc lo hi := by
    intro x hx
    have hcoord : ∀ i : Fin 4, -ρ ≤ (f x) i ∧ (f x) i ≤ ρ := by
      intro i
      apply abs_le.mp
      calc
        |(f x) i| ≤ ‖f x‖ := coordinate_abs_le_norm _ _
        _ = ‖x‖ := f.norm_map x
        _ ≤ ρ := hx.1
    change (∀ i, lo i ≤ (f x) i) ∧ (∀ i, (f x) i ≤ hi i)
    constructor
    · intro i
      by_cases hi0 : i = 0
      · simpa [lo, hi0] using hx.2.1
      · simpa [lo, hi0] using (hcoord i).1
    · intro i
      by_cases hi0 : i = 0
      · simpa [hi, hi0] using hx.2.2
      · simpa [hi, hi0] using (hcoord i).2
  have hbox :
      volume (Set.Icc lo hi) =
        ENNReal.ofReal ((b - a) * (2 * ρ) ^ 3) := by
    have hwidth : 0 ≤ b - a := sub_nonneg.mpr hab
    have hdiam : 0 ≤ 2 * ρ := mul_nonneg (by norm_num) hρ
    rw [volume_Icc_pi, ENNReal.ofReal_mul hwidth,
      ENNReal.ofReal_pow hdiam]
    norm_num [lo, hi, Fin.prod_univ_four, sub_neg_eq_add,
      two_mul, pow_succ, mul_assoc]
  calc
    _ ≤ volume (g ⁻¹' Set.Icc lo hi) := measure_mono hsub
    _ = volume (Set.Icc lo hi) := hmeasure
    _ = _ := hbox

private lemma exists_slab_coordinates (n : E4) (hn : n ≠ 0) :
    ∃ f : E4 ≃ₗᵢ[ℝ] E4, ∀ x : E4,
      (f x) 0 = ⟪n, x⟫_ℝ / ‖n‖ := by
  let e : E4 := WithLp.toLp 2 ![1, 0, 0, 0]
  have he : ‖e‖ = 1 := by
    norm_num [e, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  have heinner (x : E4) : ⟪e, x⟫_ℝ = x 0 := by
    first
    | change (∑ i : Fin 4, x i * e i) = x 0
    | change (∑ i : Fin 4, e i * x i) = x 0
    simp [e, Fin.sum_univ_four]
  let z : E4 := ‖n‖ • e
  have hz : ‖n‖ = ‖z‖ := by
    simp [z, norm_smul, he]
  let f : E4 ≃ₗᵢ[ℝ] E4 := Submodule.reflection (ℝ ∙ (n - z))ᗮ
  have hf : f n = z := by
    exact Submodule.reflection_sub hz
  refine ⟨f, ?_⟩
  intro x
  have hinner := f.inner_map_map n x
  rw [hf] at hinner
  have hmul : ‖n‖ * (f x) 0 = ⟪n, x⟫_ℝ := by
    simpa [z, inner_smul_left, heinner] using hinner
  apply (eq_div_iff (norm_pos_iff.mpr hn).ne').mpr
  exact (mul_comm _ _).trans hmul

/-- Slabs in a ball have volume at most a constant times their width. -/
theorem slab_volume (ρ : ℝ) (hρ : 0 < ρ) : ∃ C : ℝ, 0 < C ∧ ∀ (n : E4) (a b : ℝ), n ≠ 0 → a ≤ b →
    volume {x : E4 | ‖x‖ ≤ ρ ∧ a ≤ ⟪n, x⟫_ℝ ∧ ⟪n, x⟫_ℝ ≤ b} ≤ ENNReal.ofReal (C * (b - a) / ‖n‖) := by
  refine ⟨(2 * ρ) ^ 3, by positivity, ?_⟩
  intro n a b hn hab
  obtain ⟨f, hf⟩ := exists_slab_coordinates n hn
  have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hn
  have hsub :
      {x : E4 | ‖x‖ ≤ ρ ∧ a ≤ ⟪n, x⟫_ℝ ∧ ⟪n, x⟫_ℝ ≤ b} ⊆
        {x : E4 | ‖x‖ ≤ ρ ∧
          a / ‖n‖ ≤ (f x) 0 ∧ (f x) 0 ≤ b / ‖n‖} := by
    intro x hx
    refine ⟨hx.1, ?_, ?_⟩
    · rw [hf x]
      exact div_le_div_of_nonneg_right hx.2.1 hnpos.le
    · rw [hf x]
      exact div_le_div_of_nonneg_right hx.2.2 hnpos.le
  calc
    _ ≤ volume {x : E4 | ‖x‖ ≤ ρ ∧
        a / ‖n‖ ≤ (f x) 0 ∧ (f x) 0 ≤ b / ‖n‖} :=
      measure_mono hsub
    _ ≤ ENNReal.ofReal ((b / ‖n‖ - a / ‖n‖) * (2 * ρ) ^ 3) :=
      volume_isometric_coordinate_slab_le ρ hρ.le f _ _
        (div_le_div_of_nonneg_right hab hnpos.le)
    _ = ENNReal.ofReal ((2 * ρ) ^ 3 * (b - a) / ‖n‖) := by
      congr 1
      ring

/-- If finitely many half-spaces `⟪n i, x⟫ ≤ c i` with `‖n i‖ ≥ m` are changed by at most `ε`, the volume of their intersection
with a ball changes by at most `C ε`. -/
theorem polytope_stable (k : ℕ) (ρ m : ℝ) (hρ : 0 < ρ) (hm : 0 < m) : ∃ C : ℝ, 0 < C ∧
    ∀ (n n' : Fin k → E4) (c c' : Fin k → ℝ) (ε : ℝ), 0 ≤ ε → (∀ i, m ≤ ‖n i‖) → (∀ i, ‖n' i - n i‖ ≤ ε) →
      (∀ i, |c' i - c i| ≤ ε) →
        |(volume {x : E4 | ‖x‖ ≤ ρ ∧ ∀ i, ⟪n' i, x⟫_ℝ ≤ c' i}).toReal -
          (volume {x : E4 | ‖x‖ ≤ ρ ∧ ∀ i, ⟪n i, x⟫_ℝ ≤ c i}).toReal| ≤ C * ε := by
  classical
  obtain ⟨L, hL, hslab⟩ := slab_volume ρ hρ
  let T : ℝ := L * (2 * (ρ + 1)) / m
  have hT : 0 < T := by
    dsimp [T]
    positivity
  refine ⟨((k : ℝ) + 1) * T, by positivity, ?_⟩
  intro n n' c c' ε hε hn hnn hcc
  let δ : ℝ := (ρ + 1) * ε
  let S : Fin k → Set E4 := fun i =>
    {x : E4 | ‖x‖ ≤ ρ ∧
      c i - δ ≤ ⟪n i, x⟫_ℝ ∧ ⟪n i, x⟫_ℝ ≤ c i + δ}
  have hδ : 0 ≤ δ := by
    dsimp [δ]
    positivity
  have hcover :=
    halfspace_difference_cover hρ.le hε n n' c c' hnn hcc
  have hS : ∀ i, volume (S i) ≤ ENNReal.ofReal (T * ε) := by
    intro i
    have hni : n i ≠ 0 := by
      intro hz
      have hi := hn i
      rw [hz, norm_zero] at hi
      exact (not_le_of_gt hm) hi
    have hwidth : c i - δ ≤ c i + δ := by linarith
    calc
      volume (S i) ≤
          ENNReal.ofReal (L * ((c i + δ) - (c i - δ)) / ‖n i‖) :=
        hslab (n i) (c i - δ) (c i + δ) hni hwidth
      _ ≤ ENNReal.ofReal (T * ε) := by
        apply ENNReal.ofReal_le_ofReal
        calc
          L * ((c i + δ) - (c i - δ)) / ‖n i‖ =
              L * (2 * δ) / ‖n i‖ := by ring
          _ ≤ L * (2 * δ) / m :=
            div_le_div_of_nonneg_left (by positivity) hm (hn i)
          _ = T * ε := by
            dsimp [T, δ]
            ring
  have hbound :
      |(volume {x : E4 | ‖x‖ ≤ ρ ∧ ∀ i, ⟪n' i, x⟫_ℝ ≤ c' i}).toReal -
        (volume {x : E4 | ‖x‖ ≤ ρ ∧ ∀ i, ⟪n i, x⟫_ℝ ≤ c i}).toReal| ≤
        (k : ℝ) * (T * ε) := by
    exact volume_difference_le_of_cover S
      (bounded_halfspaces_volume_ne_top ρ n' c')
      (bounded_halfspaces_volume_ne_top ρ n c)
      (fun _ hx => hcover (Or.inl hx))
      (fun _ hx => hcover (Or.inr hx))
      (T * ε) (mul_nonneg hT.le hε) hS
  calc
    _ ≤ (k : ℝ) * (T * ε) := hbound
    _ ≤ (((k : ℝ) + 1) * T) * ε := by
      nlinarith [mul_nonneg hT.le hε]

end D4Crystallization
