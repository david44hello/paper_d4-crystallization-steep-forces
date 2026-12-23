-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.FinCases

public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter

/-! ## The two cosets of `H` in integer coordinates -/

/-- The point `2z` of the even coset `2ℤ⁴`. -/
private def evenV (z : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => 2 * (z i : ℝ))

/-- The point `(1,1,1,1) + 2z` of the odd coset. -/
private def oddV (z : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => 1 + 2 * (z i : ℝ))

private lemma evenV_apply (z : Fin 4 → ℤ) (i : Fin 4) : evenV z i = 2 * (z i : ℝ) := rfl

private lemma oddV_apply (z : Fin 4 → ℤ) (i : Fin 4) : oddV z i = 1 + 2 * (z i : ℝ) := rfl

private lemma evenV_injective : Function.Injective evenV := by
  intro z z' h
  funext i
  have := congrArg (fun v : E4 => v i) h
  simp only [evenV_apply] at this
  have : (z i : ℝ) = z' i := by linarith
  exact_mod_cast this

private lemma oddV_injective : Function.Injective oddV := by
  intro z z' h
  funext i
  have := congrArg (fun v : E4 => v i) h
  simp only [oddV_apply] at this
  have : (z i : ℝ) = z' i := by linarith
  exact_mod_cast this

private lemma norm_sq_evenV (z : Fin 4 → ℤ) :
    ‖evenV z‖ ^ 2 = 4 * ((∑ i, z i ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [evenV_apply]; ring

private lemma norm_sq_oddV (z : Fin 4 → ℤ) :
    ‖oddV z‖ ^ 2 = ((∑ i, (2 * z i + 1) ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [oddV_apply]; ring

private lemma evenV_mem_H (z : Fin 4 → ℤ) : evenV z ∈ H := Or.inl ⟨z, fun _ => rfl⟩

private lemma oddV_mem_H (z : Fin 4 → ℤ) : oddV z ∈ H := Or.inr ⟨z, fun _ => rfl⟩

private lemma mem_H_cases {v : E4} (hv : v ∈ H) : (∃ z, v = evenV z) ∨ ∃ z, v = oddV z := by
  rcases hv with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact Or.inl ⟨z, by ext i; rw [hz i, evenV_apply]⟩
  · exact Or.inr ⟨z, by ext i; rw [hz i, oddV_apply]⟩

/-- Every vector of `H` has integer coordinates. -/
private lemma mem_H_int {v : E4} (hv : v ∈ H) : ∃ w : Fin 4 → ℤ, ∀ i, v i = w i := by
  rcases mem_H_cases hv with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact ⟨fun i => 2 * z i, fun i => by rw [evenV_apply]; push_cast; ring⟩
  · exact ⟨fun i => 1 + 2 * z i, fun i => by rw [oddV_apply]; push_cast; ring⟩

private lemma sq_le_sum_sq {w : Fin 4 → ℤ} (i : Fin 4) : w i ^ 2 ≤ ∑ j, w j ^ 2 :=
  Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)

private lemma sq_le_sum_odd_sq {z : Fin 4 → ℤ} (i : Fin 4) :
    (2 * z i + 1) ^ 2 ≤ ∑ j, (2 * z j + 1) ^ 2 :=
  Finset.single_le_sum (f := fun j => (2 * z j + 1) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

private lemma norm_eq_two_iff (x : E4) : ‖x‖ = 2 ↔ ‖x‖ ^ 2 = 4 := by
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have h' : ‖x‖ ^ 2 = 2 ^ 2 := by rw [h]; norm_num
    exact (pow_left_inj₀ (norm_nonneg x) (by norm_num) two_ne_zero).1 h'

/-! ## The shells `k ≤ 12` as finite integer computations -/

/-- Even coset: `z ∈ [-3,3]⁴` with `|2z|² = 4k`. -/
private def evenSet (k : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-3) 3).filter fun z => ∑ i, z i ^ 2 = (k : ℤ)

/-- Odd coset: `z ∈ [-3,2]⁴` with `|1 + 2z|² = 4k`. -/
private def oddSet (k : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-3) 2).filter fun z =>
    ∑ i, (2 * z i + 1) ^ 2 = 4 * (k : ℤ)

private lemma shell_eq_union (k : ℕ) (hk : k ≤ 12) :
    {v : E4 | v ∈ H ∧ ‖v‖ ^ 2 = 4 * k} =
      evenV '' (evenSet k : Set (Fin 4 → ℤ)) ∪ oddV '' (oddSet k : Set (Fin 4 → ℤ)) := by
  ext v
  simp only [Set.mem_union, Set.mem_image, evenSet, oddSet, Finset.coe_filter,
    Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨hv, hn⟩
    rcases mem_H_cases hv with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · have hs : ∑ i, z i ^ 2 = (k : ℤ) := by
        rw [norm_sq_evenV] at hn
        have : ((∑ i, z i ^ 2 : ℤ) : ℝ) = (k : ℝ) := by linarith
        exact_mod_cast this
      refine Or.inl ⟨z, ⟨fun i => ?_, hs⟩, rfl⟩
      have := sq_le_sum_sq (w := z) i
      have hk' : (k : ℤ) ≤ 12 := by exact_mod_cast hk
      constructor <;> nlinarith
    · have hs : ∑ i, (2 * z i + 1) ^ 2 = 4 * (k : ℤ) := by
        rw [norm_sq_oddV] at hn
        exact_mod_cast hn
      refine Or.inr ⟨z, ⟨fun i => ?_, hs⟩, rfl⟩
      have := sq_le_sum_odd_sq (z := z) i
      have hk' : (k : ℤ) ≤ 12 := by exact_mod_cast hk
      constructor <;> nlinarith
  · rintro (⟨z, ⟨-, hs⟩, rfl⟩ | ⟨z, ⟨-, hs⟩, rfl⟩)
    · refine ⟨evenV_mem_H z, ?_⟩
      rw [norm_sq_evenV, hs]
      push_cast
      ring
    · refine ⟨oddV_mem_H z, ?_⟩
      rw [norm_sq_oddV, hs]
      push_cast
      ring

private lemma evenV_ne_oddV (z z' : Fin 4 → ℤ) : evenV z ≠ oddV z' := by
  intro h
  have := congrArg (fun v : E4 => v 0) h
  simp only [evenV_apply, oddV_apply] at this
  have h' : ((2 * z 0 : ℤ) : ℝ) = ((1 + 2 * z' 0 : ℤ) : ℝ) := by push_cast; linarith
  have h'' : 2 * z 0 = 1 + 2 * z' 0 := by exact_mod_cast h'
  omega

/-- The number of integer vectors of the `k`-th shell, split by coset. -/
private def shellCnt (k : ℕ) : ℕ := (evenSet k).card + (oddSet k).card

private lemma shellCount_eq (k : ℕ) (hk : k ≤ 12) : shellCount k = shellCnt k := by
  rw [shellCount, shell_eq_union k hk, Set.ncard_union_eq, Set.ncard_image_of_injective _
    evenV_injective, Set.ncard_image_of_injective _ oddV_injective, Set.ncard_coe_finset,
    Set.ncard_coe_finset, shellCnt]
  · rw [Set.disjoint_left]
    rintro v ⟨z, -, rfl⟩ ⟨z', -, h⟩
    exact evenV_ne_oddV z z' h.symm

/-- The kernel computation: the twelve shell counts against `24 ∑_{d ∣ k, d odd} d`. -/
private lemma shellCnt_divisors :
    ∀ k ∈ Finset.Icc 1 12, shellCnt k = 24 * ∑ d ∈ k.divisors with Odd d, d := by
  decide +kernel

private lemma shellCount_divisors (k : ℕ) (hk : k ∈ Finset.Icc 1 12) :
    shellCount k = 24 * ∑ d ∈ k.divisors with Odd d, d := by
  rw [shellCount_eq k (Finset.mem_Icc.1 hk).2]
  exact shellCnt_divisors k hk

theorem app_A_shell_table_proof :
    (List.range 12).map (fun i => shellCount (i + 1)) =
        [24, 24, 96, 24, 144, 96, 192, 24, 312, 144, 288, 96] ∧
      ∀ k ∈ Finset.Icc 1 12, shellCount k = 24 * ∑ d ∈ k.divisors with Odd d, d := by
  refine ⟨?_, shellCount_divisors⟩
  have hmap : (List.range 12).map (fun i => shellCount (i + 1)) =
      (List.range 12).map (fun i => 24 * ∑ d ∈ (i + 1).divisors with Odd d, d) :=
    List.map_congr_left fun i hi =>
      shellCount_divisors (i + 1) (by simp only [List.mem_range] at hi; simp; omega)
  rw [hmap]
  decide +kernel

/-! ## (1.3) The root shell -/

/-- The even part of the root shell: `∑ zᵢ² = 1` forces one `zₖ = ±1` and the rest `0`. -/
private lemma even_root_cases_box : ∀ z ∈ Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-1 : ℤ) 1,
    ∑ i, z i ^ 2 = 1 → ∃ k : Fin 4, (z k = 1 ∨ z k = -1) ∧ ∀ j, j ≠ k → z j = 0 := by
  decide +kernel

private lemma even_root_cases (z : Fin 4 → ℤ) (hz : ∑ i, z i ^ 2 = 1) :
    ∃ k : Fin 4, (z k = 1 ∨ z k = -1) ∧ ∀ j, j ≠ k → z j = 0 := by
  refine even_root_cases_box z (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_) hz
  have := sq_le_sum_sq (w := z) i
  constructor <;> nlinarith

/-- An odd integer has square at least `1`. -/
private lemma one_le_odd_sq (z : ℤ) : 1 ≤ (1 + 2 * (z : ℝ)) ^ 2 := by
  rcases le_or_gt 0 z with h | h
  · have : (0 : ℝ) ≤ z := by exact_mod_cast h
    nlinarith
  · have : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    nlinarith

private lemma R_char : R = {x : E4 | (∃ k : Fin 4, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          x = WithLp.toLp 2 (fun i => if i = k then 2 * σ else 0)) ∨
        ∀ i, x i = 1 ∨ x i = -1} := by
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    have hsq : ∑ i, x i ^ 2 = 4 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hn]; norm_num
    rcases mem_H_cases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · left
      have hz1 : ∑ i, z i ^ 2 = 1 := by
        have h4 := norm_sq_evenV z
        rw [(norm_eq_two_iff _).1 hn] at h4
        have : ((∑ i, z i ^ 2 : ℤ) : ℝ) = 1 := by linarith
        exact_mod_cast this
      obtain ⟨k, hk, h0⟩ := even_root_cases z hz1
      refine ⟨k, (z k : ℝ), by rcases hk with h | h <;> simp [h], ?_⟩
      ext i
      rw [evenV_apply, PiLp.toLp_apply]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, h0 i hik]
    · right
      intro i
      have hge : ∀ j, 1 ≤ oddV z j ^ 2 := fun j => by rw [oddV_apply]; exact one_le_odd_sq _
      have hsum0 : ∑ j, (oddV z j ^ 2 - 1) = 0 := by
        rw [Finset.sum_sub_distrib, hsq]; simp
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.2 (hge j))).1 hsum0 i
        (Finset.mem_univ i)
      have hprod : (oddV z i - 1) * (oddV z i + 1) = 0 := by linear_combination hi
      rcases mul_eq_zero.1 hprod with h | h
      · left; linarith
      · right; linarith
  · rintro (⟨k, σ, hσ, rfl⟩ | h)
    · obtain ⟨s, hs, hs2⟩ : ∃ s : ℤ, (s : ℝ) = σ ∧ s ^ 2 = 1 := by
        rcases hσ with rfl | rfl
        · exact ⟨1, by simp, by norm_num⟩
        · exact ⟨-1, by simp, by norm_num⟩
      have hv : (WithLp.toLp 2 (fun i => if i = k then 2 * σ else 0) : E4) =
          evenV (fun i => if i = k then s else 0) := by
        ext i
        rw [evenV_apply, PiLp.toLp_apply]
        split_ifs <;> simp [hs]
      rw [hv]
      refine ⟨evenV_mem_H _, (norm_eq_two_iff _).2 ?_⟩
      rw [norm_sq_evenV]
      have : ∑ i, (if i = k then s else 0) ^ 2 = 1 := by
        simp [ite_pow, hs2]
      rw [this]
      norm_num
    · have hv : x = oddV (fun i => if x i = 1 then 0 else -1) := by
        ext i
        rw [oddV_apply]
        rcases h i with hi | hi <;> rw [hi] <;> norm_num
      refine ⟨hv ▸ oddV_mem_H _, (norm_eq_two_iff _).2 ?_⟩
      have h1 : ∀ i, x i ^ 2 = 1 := fun i => by rcases h i with hi | hi <;> simp [hi]
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_congr rfl fun i _ => h1 i]
      simp

private lemma R_eq_shell : R = {v : E4 | v ∈ H ∧ ‖v‖ ^ 2 = 4 * ((1 : ℕ) : ℝ)} := by
  ext v
  show v ∈ H ∧ ‖v‖ = 2 ↔ v ∈ H ∧ ‖v‖ ^ 2 = 4 * ((1 : ℕ) : ℝ)
  rw [norm_eq_two_iff, Nat.cast_one, mul_one]

theorem eq_1_3_root_shell_proof :
    R = {x : E4 | (∃ k : Fin 4, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          x = WithLp.toLp 2 (fun i => if i = k then 2 * σ else 0)) ∨
        ∀ i, x i = 1 ∨ x i = -1} ∧
      R.ncard = 24 := by
  refine ⟨R_char, ?_⟩
  have h1 : shellCount 1 = 24 := by
    rw [shellCount_divisors 1 (by simp)]
    decide +kernel
  rw [R_eq_shell]
  exact h1

/-! ## §1.1 Cubic growth of the shells -/

private lemma shellCount_le (k : ℕ) : shellCount k ≤ (2 * Nat.sqrt (4 * k) + 1) ^ 3 * 2 := by
  set M := Nat.sqrt (4 * k) with hM
  let T : Finset (ℤ × ℤ × ℤ × Bool) :=
    Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.univ
  have hT : T.card = (2 * M + 1) ^ 3 * 2 := by
    simp only [T, Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_bool]
    have : (M + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [this]
    ring
  let f : E4 → ℤ × ℤ × ℤ × Bool := fun v => (⌊v 0⌋, ⌊v 1⌋, ⌊v 2⌋, decide (0 ≤ v 3))
  have hsum : ∀ v : E4, ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := fun v => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  have hle := Set.ncard_le_ncard_of_injOn (s := {v : E4 | v ∈ H ∧ ‖v‖ ^ 2 = 4 * k})
    (t := (T : Set (ℤ × ℤ × ℤ × Bool))) f ?_ ?_ (Finset.finite_toSet T)
  · rw [Set.ncard_coe_finset, hT] at hle
    exact hle
  · rintro v ⟨hv, hn⟩
    obtain ⟨w, hw⟩ := mem_H_int hv
    have hs : ∑ i, w i ^ 2 = 4 * (k : ℤ) := by
      rw [EuclideanSpace.real_norm_sq_eq] at hn
      have : ((∑ i, w i ^ 2 : ℤ) : ℝ) = ((4 * k : ℤ) : ℝ) := by
        push_cast; rw [← hn]; exact Finset.sum_congr rfl fun i _ => by rw [hw i]
      exact_mod_cast this
    have hb : ∀ i, -(M : ℤ) ≤ w i ∧ w i ≤ M := fun i => by
      have h1 := sq_le_sum_sq (w := w) i
      have h2 : (w i).natAbs ≤ M := by
        rw [hM]
        apply Nat.le_sqrt.2
        have h3 : (((w i).natAbs * (w i).natAbs : ℕ) : ℤ) ≤ ((4 * k : ℕ) : ℤ) := by
          push_cast
          nlinarith [abs_mul_abs_self (w i), h1, hs]
        exact_mod_cast h3
      have h4 : |w i| ≤ (M : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h2
      exact abs_le.1 h4
    simp only [T, f, Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc,
      Finset.coe_univ, Set.mem_univ, and_true, hw, Int.floor_intCast]
    exact ⟨hb 0, hb 1, hb 2⟩
  · rintro v ⟨hv, hn⟩ v' ⟨hv', hn'⟩ hfe
    obtain ⟨w, hw⟩ := mem_H_int hv
    obtain ⟨w', hw'⟩ := mem_H_int hv'
    simp only [f, Prod.mk.injEq, hw, hw', Int.floor_intCast] at hfe
    obtain ⟨h0, h1, h2, h3⟩ := hfe
    have e0 : v 0 = v' 0 := by rw [hw, hw', h0]
    have e1 : v 1 = v' 1 := by rw [hw, hw', h1]
    have e2 : v 2 = v' 2 := by rw [hw, hw', h2]
    have hsq : v 3 ^ 2 = v' 3 ^ 2 := by
      rw [hsum] at hn hn'
      rw [e0, e1, e2] at hn
      linarith
    have hsign : (0 ≤ v 3 ↔ 0 ≤ v' 3) := by
      rw [← hw 3, ← hw' 3] at h3
      simpa using h3
    have e3 : v 3 = v' 3 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
      · exact h
      · by_cases hp : 0 ≤ v 3
        · have := hsign.1 hp; linarith
        · have hn3 : ¬ 0 ≤ v' 3 := fun h' => hp (hsign.2 h')
          push Not at hp hn3
          linarith
    ext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3

theorem sec1_1_shell_growth_proof :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (shellCount k : ℝ) ≤ C * (2 * √(k : ℝ)) ^ 3 := by
  refine ⟨32, fun k hk => ?_⟩
  set M := Nat.sqrt (4 * k)
  have hcount : (shellCount k : ℝ) ≤ ((2 * M + 1) ^ 3 * 2 : ℕ) := by
    exact_mod_cast shellCount_le k
  have hsqrt4 : √(((4 * k : ℕ) : ℝ)) = 2 * √(k : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hMle : (M : ℝ) ≤ 2 * √(k : ℝ) := hsqrt4 ▸ Real.nat_sqrt_le_real_sqrt
  have hk1 : (1 : ℝ) ≤ √(k : ℝ) := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  set s := 2 * √(k : ℝ) with hs
  have ha : 2 * (M : ℝ) + 1 ≤ 5 / 2 * s := by linarith
  have ha0 : 0 ≤ 2 * (M : ℝ) + 1 := by positivity
  have hpow := pow_le_pow_left₀ ha0 ha 3
  have hs3 : 0 ≤ s ^ 3 := by positivity
  push_cast at hcount
  nlinarith

/-! ## Lemma 2.2: the covering cosine of the root directions -/

theorem lemma_2_2_covering_cosine_proof (u : E4) (hu : ‖u‖ = 1) :
    ∃ r ∈ R, 1 / √2 ≤ inner ℝ u ((1 / 2 : ℝ) • r) := by
  have hsum : ∑ i, u i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hu]; norm_num
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hspos : 0 < √2 := by positivity
  have hc : 1 / √2 = √2 / 2 := by field_simp; linarith
  have hinner : ∀ f : Fin 4 → ℝ,
      inner ℝ u ((1 / 2 : ℝ) • (WithLp.toLp 2 f : E4)) = (1 / 2) * ∑ i, f i * u i := by
    intro f
    rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  rw [hc]
  by_cases hbig : ∃ k, √2 / 2 ≤ |u k|
  · obtain ⟨k, hk⟩ := hbig
    refine ⟨WithLp.toLp 2 (fun i => if i = k then 2 * (if 0 ≤ u k then 1 else -1) else 0),
      ?_, ?_⟩
    · rw [R_char]
      left
      refine ⟨k, if 0 ≤ u k then 1 else -1, ?_, rfl⟩
      by_cases h : 0 ≤ u k <;> simp [h]
    · rw [hinner]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases h : 0 ≤ u k
      · simp only [h, ite_true]; rw [abs_of_nonneg h] at hk; linarith
      · simp only [h, ite_false]; rw [abs_of_neg (lt_of_not_ge h)] at hk; linarith
  · push Not at hbig
    refine ⟨WithLp.toLp 2 (fun i => if 0 ≤ u i then 1 else -1), ?_, ?_⟩
    · rw [R_char]
      right
      intro i
      by_cases h : 0 ≤ u i <;> simp [h]
    · rw [hinner]
      have habs : ∀ i, (if 0 ≤ u i then (1 : ℝ) else -1) * u i = |u i| := fun i => by
        by_cases h : 0 ≤ u i
        · simp [h, abs_of_nonneg h]
        · simp [h, abs_of_neg (lt_of_not_ge h)]
      rw [Finset.sum_congr rfl fun i _ => habs i]
      set S := ∑ i, |u i| with hS
      have h1 : ∀ i, |u i| ^ 2 ≤ √2 / 2 * |u i| := fun i => by
        nlinarith [abs_nonneg (u i), hbig i]
      have h2 : 1 ≤ √2 / 2 * S := by
        calc (1 : ℝ) = ∑ i, |u i| ^ 2 := by rw [← hsum]; simp [sq_abs]
          _ ≤ ∑ i, √2 / 2 * |u i| := Finset.sum_le_sum fun i _ => h1 i
          _ = √2 / 2 * S := by rw [hS, Finset.mul_sum]
      have h3 : √2 * (√2 / 2 * S) = S := by
        rw [show √2 * (√2 / 2 * S) = (√2 * √2) / 2 * S by ring, hs2]; ring
      have h4 : √2 ≤ S := by
        calc √2 = √2 * 1 := by ring
          _ ≤ √2 * (√2 / 2 * S) := mul_le_mul_of_nonneg_left h2 hspos.le
          _ = S := h3
      linarith

end D4Crystallization
