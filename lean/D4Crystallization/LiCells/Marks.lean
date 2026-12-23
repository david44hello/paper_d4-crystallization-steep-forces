-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.Dispersion

@[expose] public section

/-! Omitted-site amplitudes. Replace the irrational cube roots in the
    mixed cap by smaller rational numbers. -/
noncomputable section
namespace D4
open Finset
variable {ι : Type*}

def norm2 (Q : Finset ι) (a : ι → ℝ) := ∑ j ∈ Q, (a j)^2

lemma normNonneg (Q : Finset ι) (a : ι → ℝ) : 0 ≤ norm2 Q a :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma eachSquare {Q : Finset ι} (a : ι → ℝ) {j : ι} (h : j ∈ Q) :
    (a j)^2 ≤ norm2 Q a := single_le_sum (fun i _ => sq_nonneg (a i)) h

lemma massSquare (Q : Finset ι) (b : ι → ℝ) (bp : ∀ i ∈ Q, 0 ≤ b i) :
    (mass Q b)^2 ≤ (norm2 Q b)^3 := by
  have step : mass Q b ≤ Real.sqrt (norm2 Q b) * norm2 Q b := by
    unfold mass
    conv_rhs =>
      arg 2
      unfold norm2
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h := (sq_le_sq₀ (bp i hi) (Real.sqrt_nonneg (norm2 Q b))).mp
      ((eachSquare b hi).trans (Real.sq_sqrt (normNonneg Q b)).ge)
    rw [show (b i)^3 = b i * (b i)^2 by ring]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have h : 0 ≤ mass Q b := sum_nonneg fun i hi => pow_nonneg (bp i hi) _
  have e := pow_le_pow_left₀ h step 2
  rw [mul_pow,Real.sq_sqrt (normNonneg Q b)] at e
  linarith only [e]

/-- Either a common denominator saturates the amplitude norm, or its
    fixed lower bound k gives the cubic comparison. -/
lemma amplitudes {k q : ℝ} (Q : Finset ι) (b : ι → ℝ)
    (bp : ∀ j ∈ Q, 0 ≤ b j) (kp : 0 < k) (kq : k^3 ≤ q)
    (mq : mass Q b ≤ q) :
    ∃ a : ι → ℝ, (∀ j ∈ Q, 0 ≤ a j ∧ a j ≤ 1 ∧ k*a j ≤ b j) ∧
      norm2 Q a ≤ 1 ∧ (mass Q b)^2 ≤ q^2 * (norm2 Q a)^3 := by
  let z := max k (Real.sqrt (norm2 Q b))
  have kz : k ≤ z := le_max_left _ _
  have zp := kp.trans_le kz
  let a (j : ι) := b j / z
  have eq (j : ι) : z*a j = b j := mul_div_cancel₀ _ zp.ne'
  have idn : z^2 * norm2 Q a = norm2 Q b := by
    rw [norm2, norm2, mul_sum]
    exact sum_congr rfl fun j _ => by rw [← mul_pow, eq]
  have top : norm2 Q a ≤ 1 := by
    apply le_of_mul_le_mul_left _ (pow_pos zp 2)
    rw [mul_one,idn,← Real.sq_sqrt (normNonneg Q b)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  refine ⟨a,?_,top,?_⟩
  · intro j hj
    have pos := div_nonneg (bp j hj) zp.le
    have one := (eachSquare a hj).trans top
    change 0 ≤ a j at pos
    refine ⟨pos, ?_, (mul_le_mul_of_nonneg_right kz pos).trans (eq j).le⟩
    nlinarith only [one]
  · rcases le_total (Real.sqrt (norm2 Q b)) k with h|h
    · have zk : z = k := max_eq_left h
      have qv := pow_le_pow_left₀ (pow_pos kp 3).le kq 2
      refine (massSquare Q b bp).trans ?_
      rw [← idn,zk]
      calc
        (k^2 * norm2 Q a)^3 = (k^3)^2 * (norm2 Q a)^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right qv (pow_nonneg (normNonneg Q a) _)
    · have zz : z^2 = norm2 Q b := by
        rw [show z = Real.sqrt (norm2 Q b) from max_eq_right h]
        exact Real.sq_sqrt (normNonneg Q b)
      have sat : norm2 Q a = 1 := by
        apply mul_left_cancel₀ (pow_pos zp 2).ne'
        rw [mul_one,idn,zz]
      rw [sat,one_pow,mul_one]
      exact pow_le_pow_left₀ (sum_nonneg fun j hj => pow_nonneg (bp j hj) _) mq _

lemma sumBound {Q : Finset ι} {a : ι → ℝ} (cnt : Q.card ≤ 54) (n : norm2 Q a ≤ 1) :
    (∑ j ∈ Q, a j) ≤ 7.34847 ∧
    (∑ j ∈ Q, a j)^2 - norm2 Q a ≤ 53*norm2 Q a := by
  have c : (Q.card : ℝ) ≤ 54 := by exact_mod_cast cnt
  have k := sum_mul_sq_le_sq_mul_sq Q (fun _ => (1:ℝ)) a
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at k
  have z : (∑ j ∈ Q, a j)^2 ≤ 54 * norm2 Q a :=
    k.trans (mul_le_mul_of_nonneg_right c (normNonneg Q a))
  constructor
  · nlinarith only [z,n]
  · linarith only [z]

end D4
