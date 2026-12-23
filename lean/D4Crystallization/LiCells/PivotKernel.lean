-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.TransverseStar

@[expose] public section

/-!
# Positive kernels with a pivot or a free site

All degrees, arbitrary real weights and leg features. The three-point
polynomial is defined on the entire Gram domain without dividing by a
projected length. In particular it remains valid for antipodal legs.
-/

noncomputable section
namespace D4
namespace Zonal
open Finset
open scoped RealInnerProductSpace

/-- The solid kernel as a polynomial in the dot product and the product
of squared lengths. -/
def solid (d : ℕ) (t q : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | n+2 => alpha d (n+1) * (t * solid d t q (n+1)) -
      beta d (n+1) * (q * solid d t q n)

theorem solid_eq {d : ℕ} (n : ℕ) (x y : V d) :
    (H d n).v x y = solid d (xy x y) (len x * len y) n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ha hb =>
    change alpha d (k+1)*(xy x y*(H d (k+1)).v x y) -
      beta d (k+1)*(len x*len y*(H d k).v x y) = _
    rw [solid,hb,ha]

theorem solid_diag {d : ℕ} (hd : 3 ≤ d) (n : ℕ) (t : ℝ) :
    solid d t (t*t) n = t^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [solid]
  | one => simp [solid]
  | more k ha hb =>
    rw [solid,hb,ha,combine_iff hd,pow_succ,pow_succ]
    push_cast
    ring

variable {ι : Type*}

/-- Positive type under all real weights on the indicated support. -/
def PSD (S : Finset ι) (f : ι → ι → ℝ) : Prop :=
  ∀ a : ι → ℝ, 0 ≤ ∑ i ∈ S, ∑ j ∈ S, a i*a j*f i j

theorem Gram.product {d : ℕ} {k : K d} (h : Gram k) {S : Finset ι}
    (x : ι → V d) {f : ι → ι → ℝ} (hf : PSD S f) :
    PSD S (fun i j => k (x i) (x j) * f i j) := by
  intro a
  obtain ⟨α,T,w,g,hw,_,val⟩ := h
  let b (t : α) (i : ι) := a i*g t (x i)
  have eq :
      (∑ i ∈ S, ∑ j ∈ S, a i*a j*(k (x i) (x j)*f i j)) =
      ∑ t ∈ T, w t * ∑ i ∈ S, ∑ j ∈ S, b t i * b t j * f i j := by
    calc
      _ = ∑ i ∈ S, ∑ t ∈ T, ∑ j ∈ S,
          a i*a j*(w t*(g t (x i)*g t (x j))*f i j) := by
        apply sum_congr rfl
        intro i _
        simp only [val,mul_sum,sum_mul]
        exact sum_comm
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by dsimp [b]; ring
  rw [eq]
  exact sum_nonneg fun t _ => mul_nonneg (hw t) (hf _)

theorem PSD.bilinear {α : Type*} {J : Finset α} {F : α → α → ℝ} (h : PSD J F)
    (S : Finset ι) (p : ι → α → ℝ) :
    PSD S (fun i j => ∑ k ∈ J, ∑ l ∈ J, p i k * p j l * F k l) := by
  intro a
  have b := h fun k => ∑ i ∈ S, a i * p i k
  apply b.trans
  apply le_of_eq
  simp only [sum_mul_sum]
  simp only [sum_mul, mul_sum]
  calc
    _ = ∑ k ∈ J, ∑ i ∈ S, ∑ l ∈ J, ∑ j ∈ S,
        a i*p i k * (a j*p j l) * F k l := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i ∈ S, ∑ k ∈ J, ∑ j ∈ S, ∑ l ∈ J,
        a i*p i k * (a j*p j l) * F k l := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Zonal

namespace Physical
open Finset Zonal
open scoped RealInnerProductSpace

variable {ι : Type*} {S : Finset ι} {u : ι → E} {e : E}

def angularKernel (n : ℕ) (a b t : ℝ) :=
  solid 3 (t-a*b) ((1-a^2)*(1-b^2)) n

theorem angular_diag (n : ℕ) (a : ℝ) : angularKernel n a a 1 = (1-a^2)^n := by
  unfold angularKernel
  rw [← pow_two,solid_diag (by decide)]

theorem pivot_product (he : ‖e‖ = 1) (unit : ∀ i ∈ S, ‖u i‖ = 1)
    {f : ι → ι → ℝ} (hf : PSD S f) (n : ℕ) :
    PSD S (fun i j => angularKernel n ⟪e,u i⟫ ⟪e,u j⟫ ⟪u i,u j⟫ * f i j) := by
  obtain ⟨v,dot⟩ := projection he
  have norm (i) (hi : i ∈ S) : len (raw (v (u i))) = 1 - ⟪e,u i⟫^2 := by
    rw [len, xy_real,dot, real_inner_self_eq_norm_sq,unit i hi, one_pow, pow_two]
  intro a
  apply ((H_gram (d:=3) le_rfl n).product (fun i => raw (v (u i))) hf a).trans
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  dsimp only
  rw [solid_eq,xy_real,dot,norm i hi,norm j hj]
  rfl

theorem free_product (unit : ∀ i ∈ S, ‖u i‖ = 1)
    {f : ι → ι → ℝ} (hf : PSD S f) (n : ℕ) :
    PSD S (fun i j => Short.zonal n ⟪u i,u j⟫ * f i j) := by
  intro a
  apply ((H_gram (d:=4) (by decide) n).product (fun i => raw (u i)) hf a).trans
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  dsimp only
  rw [chebyshev n _ _ (by rw [len_real,unit i hi,one_pow])
    (by rw [len_real,unit j hj,one_pow]), xy_real]

theorem threeGram (he : ‖e‖ = 1) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    0 ≤ 1 + 2*⟪e,x⟫*⟪e,y⟫*⟪x,y⟫ - ⟪e,x⟫^2 - ⟪e,y⟫^2 - ⟪x,y⟫^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm
    (residual e x) (residual e y)) 2
  rw [sq_abs,mul_pow,residual_inner he,residual_length he hx,residual_length he hy] at h
  linarith only [h]

end Physical
end D4
