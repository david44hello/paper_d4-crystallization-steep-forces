-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinNorm

@[expose] public section

/-!
# Block positivity of complex coefficient kernels

The real part of the weighted complex tensor product can be used against
any real positive semidefinite block. A feature may vary with both its
observation and its row. Zero rows and observations with either column
zero are permitted. No numerical table enters here.
-/

noncomputable section
namespace D4.Spin
open Finset Zonal
open scoped ComplexConjugate

variable {s L : ℕ} {ι α : Type*}

def factor (s L : ℕ) : ℝ := 2^s / (((s:ℝ)+1)*(L+1))

theorem factor_pos (s L : ℕ) : 0 < factor s L := by unfold factor; positivity

def score (c d : Coef s L) : ℝ := factor s L * (tensor c d).re

theorem score_sum (c d : Coef s L) :
    score c d = ∑ i, (factor s L / dim i) *
      ((c i).re * (d i).re + (c i).im * (d i).im) := by
  simp only [score,tensor,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]
  ring

theorem score_symm (c d : Coef s L) : score c d = score d c := by
  rw [score_sum,score_sum]
  exact sum_congr rfl fun i _ => by ring

theorem score_scale (c d : Coef s L) (a b : ℝ) :
    score (fun i => (a:ℂ)*c i) (fun i => (b:ℂ)*d i) = a*b*score c d := by
  simp only [score_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,mul_sum]
  exact sum_congr rfl fun i _ => by ring

def contract (J : Finset α) (M : α → α → ℝ)
    (f : ι → α → Coef s L) (i j : ι) : ℝ :=
  ∑ k ∈ J, ∑ l ∈ J, M k l * score (f i k) (f j l)

theorem positive {J : Finset α} {M : α → α → ℝ} (h : PSD J M)
    (S : Finset ι) (f : ι → α → Coef s L) : PSD S (contract J M f) := by
  let P := fun r i j =>
    (∑ k ∈ J, ∑ l ∈ J, (f i k r).re * (f j l r).re * M k l) +
    (∑ k ∈ J, ∑ l ∈ J, (f i k r).im * (f j l r).im * M k l)
  have q (r : Idx s L) : PSD S (P r) := (h.bilinear S
    (fun i k => (f i k r).re)).add (h.bilinear S (fun i k => (f i k r).im))
  have eq : contract J M f = fun i j => ∑ r, (factor s L / dim r)*P r i j := by
    funext i j
    simp only [contract,score_sum,mul_sum]
    calc
      _ = ∑ k ∈ J, ∑ r, ∑ l ∈ J, M k l * (factor s L / dim r *
          ((f i k r).re * (f j l r).re + (f i k r).im * (f j l r).im)) :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro r _
        simp only [P,← sum_add_distrib,mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq]
  exact PSD.sum (f:=fun r i j => (factor s L / dim r)*P r i j)
    fun r _ => (q r).scale (div_nonneg (factor_pos _ _).le (Nat.cast_nonneg _))

theorem positive_average {J : Finset α} {M : α → α → ℝ} (h : PSD J M)
    (S : Finset ι) (f g : ι → α → Coef s L) :
    PSD S (fun i j => ∑ k ∈ J, ∑ l ∈ J,
      M k l * ((score (f i k) (f j l) + score (g i k) (g j l))/2)) := by
  have eq : (fun i j => ∑ k ∈ J, ∑ l ∈ J,
      M k l * ((score (f i k) (f j l) + score (g i k) (g j l))/2)) =
      fun i j => (1/2:ℝ)*(contract J M f i j + contract J M g i j) := by
    funext i j
    simp only [contract,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq]
  exact ((positive h S f).add (positive h S g)).scale (by norm_num)

end D4.Spin
