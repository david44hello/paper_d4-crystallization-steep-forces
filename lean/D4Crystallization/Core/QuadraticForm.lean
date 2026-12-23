-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Shells

/-!
# Functions on H that almost satisfy the parallelogram law
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- The vector `2 n e_i`. -/
def axisVec (i : Fin 4) (n : ℤ) : E4 := WithLp.toLp 2 fun k => if k = i then 2 * (n : ℝ) else 0

/-- The sign change of the coordinate `i`. -/
def flipCoord (i : Fin 4) (v : E4) : E4 := WithLp.toLp 2 fun k => if k = i then -v k else v k

/-- The permutation of coordinates. -/
def permCoord (σ : Equiv.Perm (Fin 4)) (v : E4) : E4 := WithLp.toLp 2 fun k => v (σ k)

theorem axisVec_apply (i : Fin 4) (n : ℤ) (k : Fin 4) : axisVec i n k = if k = i then 2 * (n : ℝ) else 0 := rfl

theorem axisVec_mem (i : Fin 4) (n : ℤ) : axisVec i n ∈ H := by
  refine Or.inl ⟨fun k => if k = i then n else 0, fun k => ?_⟩
  rw [axisVec_apply]
  by_cases hk : k = i <;> simp [hk]

theorem axisVec_norm (i : Fin 4) (n : ℤ) : ‖axisVec i n‖ = 2 * |(n : ℝ)| := by
  have h : ‖axisVec i n‖ ^ 2 = (2 * |(n : ℝ)|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, sq_abs]
    simp only [axisVec_apply, ite_pow]
    simp
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

theorem axisVec_add (i : Fin 4) (m n : ℤ) : axisVec i m + axisVec i n = axisVec i (m + n) := by
  ext k
  by_cases hk : k = i <;> simp [axisVec_apply, hk]
  ring

theorem axisVec_sub (i : Fin 4) (m n : ℤ) : axisVec i m - axisVec i n = axisVec i (m - n) := by
  ext k
  by_cases hk : k = i <;> simp [axisVec_apply, hk]
  ring

section
variable {f : E4 → ℝ} {E M : ℝ}

theorem axis_eq (hperm : ∀ σ, ∀ v ∈ H, f (permCoord σ v) = f v) (i : Fin 4) (n : ℤ) : f (axisVec i n) = f (axisVec 0 n) := by
  rw [← hperm (Equiv.swap 0 i) (axisVec 0 n) (axisVec_mem 0 n)]
  congr 1
  ext k
  change axisVec i n k = axisVec 0 n (Equiv.swap 0 i k)
  rw [axisVec_apply, axisVec_apply]
  have : Equiv.swap 0 i k = 0 ↔ k = i := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  simp [this]

theorem axis_neg (hflip : ∀ i, ∀ v ∈ H, f (flipCoord i v) = f v) (n : ℤ) : f (axisVec 0 (-n)) = f (axisVec 0 n) := by
  rw [← hflip 0 (axisVec 0 n) (axisVec_mem 0 n)]
  congr 1
  ext k
  change axisVec 0 (-n) k = if k = 0 then -axisVec 0 n k else axisVec 0 n k
  rw [axisVec_apply, axisVec_apply]
  by_cases hk : k = 0 <;> simp [hk]

/-- On an axis the function is `n²` times its value at `2 e₀`, up to `n² E / 2`. -/
theorem axis_quadratic (hE : 0 ≤ E) (hzero : f 0 = 0)
    (hpar : ∀ v ∈ H, ∀ w ∈ H, ‖v‖ ≤ M → ‖w‖ ≤ M → |f (v + w) + f (v - w) - 2 * f v - 2 * f w| ≤ E) (n : ℕ) (hn : 2 * (n : ℝ) ≤ M) :
    |f (axisVec 0 n) - (n : ℝ) ^ 2 * f (axisVec 0 1)| ≤ (n : ℝ) ^ 2 * E / 2 ∧
      |(f (axisVec 0 (n + 1 : ℕ)) - ((n + 1 : ℕ) : ℝ) ^ 2 * f (axisVec 0 1)) - (f (axisVec 0 n) - (n : ℝ) ^ 2 * f (axisVec 0 1))| ≤ n * E := by
  induction n with
  | zero =>
    have h0 : axisVec 0 0 = 0 := by
      ext k
      simp [axisVec_apply]
    simp [h0, hzero]
  | succ n ih =>
    push_cast at hn
    obtain ⟨h1, h2⟩ := ih (by linarith)
    have hfirst : |f (axisVec 0 (n + 1 : ℕ)) - ((n + 1 : ℕ) : ℝ) ^ 2 * f (axisVec 0 1)| ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * E / 2 := by
      push_cast at h2 ⊢
      rw [abs_le] at h1 h2 ⊢
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    refine ⟨hfirst, ?_⟩
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hlaw := hpar (axisVec 0 (n + 1 : ℕ)) (axisVec_mem _ _) (axisVec 0 1) (axisVec_mem _ _)
      (by rw [axisVec_norm]; push_cast; rw [abs_of_nonneg (by positivity)]; exact hn)
      (by rw [axisVec_norm]; push_cast; rw [abs_one]; linarith)
    rw [axisVec_add, axisVec_sub] at hlaw
    have e1 : ((n + 1 : ℕ) : ℤ) + 1 = ((n + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    rw [e1, e2] at hlaw
    push_cast at h2 hlaw ⊢
    rw [abs_le] at h2 hlaw ⊢
    constructor <;> nlinarith [h2.1, h2.2, hlaw.1, hlaw.2]

/-- Adding a component on a coordinate that was zero. -/
theorem split_axis (hflip : ∀ i, ∀ v ∈ H, f (flipCoord i v) = f v)
    (hpar : ∀ v ∈ H, ∀ w ∈ H, ‖v‖ ≤ M → ‖w‖ ≤ M → |f (v + w) + f (v - w) - 2 * f v - 2 * f w| ≤ E) (i : Fin 4) (n : ℤ) (u : E4) (hu : u ∈ H)
    (hui : u i = 0) (hun : ‖u‖ ≤ M) (hn : 2 * |(n : ℝ)| ≤ M) : |f (u + axisVec i n) - f u - f (axisVec i n)| ≤ E / 2 := by
  have h1 := hpar u hu (axisVec i n) (axisVec_mem i n) hun (by rwa [axisVec_norm])
  have hsum : u + axisVec i n ∈ H := by
    have h2 : u + axisVec i n = u - axisVec i (-n) := by
      ext k
      by_cases hk : k = i <;> simp [axisVec_apply, hk]
    rw [h2]
    exact sec1_1_H_lattice_covolume_proof.2.1 u hu _ (axisVec_mem i _)
  have h2 : u - axisVec i n = flipCoord i (u + axisVec i n) := by
    ext k
    change u k - axisVec i n k = if k = i then -(u k + axisVec i n k) else u k + axisVec i n k
    rw [axisVec_apply]
    by_cases hk : k = i
    · simp [hk, hui]
    · simp [hk]
  rw [h2, hflip i _ hsum] at h1
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

theorem partial_norm_le {u v : E4} (h : ∀ k, |u k| ≤ |v k|) : ‖u‖ ≤ ‖v‖ := by
  have : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum fun k _ => sq_le_sq.2 (h k)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem axis_int (hflip : ∀ i, ∀ v ∈ H, f (flipCoord i v) = f v) (hperm : ∀ σ, ∀ v ∈ H, f (permCoord σ v) = f v) (hE : 0 ≤ E)
    (hzero : f 0 = 0) (hpar : ∀ v ∈ H, ∀ w ∈ H, ‖v‖ ≤ M → ‖w‖ ≤ M → |f (v + w) + f (v - w) - 2 * f v - 2 * f w| ≤ E) (i : Fin 4) (n : ℤ)
    (hn : 2 * |(n : ℝ)| ≤ M) : |f (axisVec i n) - (n : ℝ) ^ 2 * f (axisVec 0 1)| ≤ (n : ℝ) ^ 2 * E / 2 := by
  rw [axis_eq hperm]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · have := (axis_quadratic hE hzero hpar m (by simpa using hn)).1
    simpa using this
  · rw [axis_neg hflip]
    have := (axis_quadratic hE hzero hpar m (by simpa using hn)).1
    simpa using this

/-- The even vectors. -/
theorem even_quadratic (hE : 0 ≤ E) (hzero : f 0 = 0)
    (hflip : ∀ i, ∀ v ∈ H, f (flipCoord i v) = f v) (hperm : ∀ σ, ∀ v ∈ H, f (permCoord σ v) = f v)
    (hpar : ∀ v ∈ H, ∀ w ∈ H, ‖v‖ ≤ M → ‖w‖ ≤ M → |f (v + w) + f (v - w) - 2 * f v - 2 * f w| ≤ E)
    (v : E4) (z : Fin 4 → ℤ) (hz : ∀ i, v i = 2 * z i) (hM : ‖v‖ ≤ M) :
    |f v - ‖v‖ ^ 2 / 4 * f (axisVec 0 1)| ≤ 3 * E / 2 + ‖v‖ ^ 2 / 8 * E := by
  have hcoord : ∀ i, 2 * |(z i : ℝ)| ≤ M := by
    intro i
    have h1 : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i
    rw [hz i, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two] at h1
    linarith
  set u1 : E4 := axisVec 0 (z 0) with hu1
  set u2 : E4 := u1 + axisVec 1 (z 1) with hu2
  set u3 : E4 := u2 + axisVec 2 (z 2) with hu3
  have hv : v = u3 + axisVec 3 (z 3) := by
    ext k
    fin_cases k <;> simp [hu1, hu2, hu3, axisVec_apply, hz]
  have m1 : u1 ∈ H := axisVec_mem _ _
  have m2 : u2 ∈ H := by
    refine Or.inl ⟨![z 0, z 1, 0, 0], fun k => ?_⟩
    fin_cases k <;> simp [hu1, hu2, axisVec_apply]
  have m3 : u3 ∈ H := by
    refine Or.inl ⟨![z 0, z 1, z 2, 0], fun k => ?_⟩
    fin_cases k <;> simp [hu1, hu2, hu3, axisVec_apply]
  have n1 : ‖u1‖ ≤ M := (partial_norm_le fun k => by fin_cases k <;> simp [hu1, axisVec_apply, hz]).trans hM
  have n2 : ‖u2‖ ≤ M := (partial_norm_le fun k => by fin_cases k <;> simp [hu1, hu2, axisVec_apply, hz]).trans hM
  have n3 : ‖u3‖ ≤ M := (partial_norm_le fun k => by fin_cases k <;> simp [hu1, hu2, hu3, axisVec_apply, hz]).trans hM
  have s1 := split_axis hflip hpar 1 (z 1) u1 m1 (by simp [hu1, axisVec_apply]) n1 (hcoord 1)
  have s2 := split_axis hflip hpar 2 (z 2) u2 m2 (by simp [hu1, hu2, axisVec_apply]) n2 (hcoord 2)
  have s3 := split_axis hflip hpar 3 (z 3) u3 m3 (by simp [hu1, hu2, hu3, axisVec_apply]) n3 (hcoord 3)
  rw [← hu2] at s1
  rw [← hu3] at s2
  rw [← hv] at s3
  have a0 := axis_int hflip hperm hE hzero hpar 0 (z 0) (hcoord 0)
  have a1 := axis_int hflip hperm hE hzero hpar 1 (z 1) (hcoord 1)
  have a2 := axis_int hflip hperm hE hzero hpar 2 (z 2) (hcoord 2)
  have a3 := axis_int hflip hperm hE hzero hpar 3 (z 3) (hcoord 3)
  rw [← hu1] at a0
  have hnorm : ‖v‖ ^ 2 = 4 * ((z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 + (z 2 : ℝ) ^ 2 + (z 3 : ℝ) ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hz 0, hz 1, hz 2, hz 3]
    ring
  rw [hnorm]
  rw [abs_le] at s1 s2 s3 a0 a1 a2 a3 ⊢
  constructor <;> nlinarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end

/-- A function on `H` that is invariant under signed permutations and satisfies the parallelogram law up to `E`
is `|v|²/4` times its value at `2 e₀`, up to `|v|² E`. -/
theorem almost_quadratic (f : E4 → ℝ) (E M : ℝ) (hE : 0 ≤ E) (hzero : f 0 = 0)
    (hflip : ∀ i, ∀ v ∈ H, f (flipCoord i v) = f v) (hperm : ∀ σ, ∀ v ∈ H, f (permCoord σ v) = f v)
    (hpar : ∀ v ∈ H, ∀ w ∈ H, ‖v‖ ≤ M → ‖w‖ ≤ M → |f (v + w) + f (v - w) - 2 * f v - 2 * f w| ≤ E)
    (v : E4) (hv : v ∈ H) (hM : 2 * ‖v‖ ≤ M) :
    |f v - ‖v‖ ^ 2 / 4 * f (axisVec 0 1)| ≤ ‖v‖ ^ 2 * E := by
  by_cases hv0 : v = 0
  · subst hv0
    simp [hzero]
  have h4 : 4 ≤ ‖v‖ ^ 2 := by nlinarith [sec1_1_H_norms_proof.1 v hv hv0]
  have hvM : ‖v‖ ≤ M := by linarith [norm_nonneg v]
  rcases hv with ⟨z, hz⟩ | ⟨z, hz⟩
  · have h := even_quadratic hE hzero hflip hperm hpar v z hz hvM
    refine h.trans ?_
    nlinarith
  · have hvH : v ∈ H := Or.inr ⟨z, hz⟩
    have h2 := even_quadratic hE hzero hflip hperm hpar (v + v) (fun i => 1 + 2 * z i) (fun i => by
      change v i + v i = _
      rw [hz i]
      push_cast
      ring) ((norm_add_le _ _).trans (by linarith))
    have h1 := hpar v hvH v hvH hvM hvM
    have hn : ‖v + v‖ ^ 2 = 4 * ‖v‖ ^ 2 := by
      have : v + v = (2 : ℝ) • v := by module
      rw [this, norm_smul]
      norm_num
      ring
    rw [sub_self, hzero] at h1
    rw [hn] at h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

end D4Crystallization
