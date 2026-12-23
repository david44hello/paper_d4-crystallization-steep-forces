-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinForms

@[expose] public section

/-!
# Weighted tensor norm for binary forms

The monomial with indices (j,p) has squared norm
1 / (choose s j * choose L p), before the common normalization.
The binomial theorem gives its reproducing kernel explicitly. Covariance
of that kernel proves invariance, via coefficient uniqueness in SpinForms.
-/

noncomputable section
namespace D4.Spin
open Finset
open scoped ComplexConjugate

variable {s L : ℕ}

def dim (i : Idx s L) : ℕ := s.choose i.1.val * L.choose i.2.val

theorem dim_pos (i : Idx s L) : 0 < dim i :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

def tensor (c d : Coef s L) : ℂ := ∑ i, conj (c i) * d i / dim i

def reprAt (s L : ℕ) (x : Arg) : Coef s L := fun i => dim i * conj (mon i x)

def herm (x y : Col) : ℂ := conj x.1 * y.1 + conj x.2 * y.2

theorem herm_swap (x y : Col) : herm x.swap y.swap = herm x y := add_comm _ _

theorem uniKernel (n : ℕ) (x y : Col) :
    (∑ i : Fin (n+1), (n.choose i.val : ℂ) * conj (power n i x) * power n i y) =
    (herm x y)^n := by
  unfold herm
  conv_rhs => rw [add_comm,add_pow,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp only [power,map_mul,map_pow,mul_pow]
  ring

theorem reprAt_ev (x y : Arg) : ev (reprAt s L x) y = herm x.1 y.1 ^ s * herm x.2 y.2 ^ L := by
  rw [← herm_swap x.2 y.2,← uniKernel,← uniKernel, sum_mul_sum]
  unfold ev
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro p _
  simp only [reprAt,dim,mon,map_mul,Nat.cast_mul]
  ring

theorem tensor_reprAt (c : Coef s L) (x : Arg) :
    tensor c (reprAt s L x) = conj (ev c x) := by
  simp only [tensor,reprAt,ev,map_sum,map_mul]
  apply sum_congr rfl
  intro i _
  have ne : (dim i : ℂ) ≠ 0 := by exact_mod_cast (dim_pos i).ne'
  field_simp

/-- Evaluators span the coefficient space. -/
theorem agree_reprAt {a b : Idx s L → ℂ}
    (h : ∀ x : Arg, (∑ i, a i * reprAt s L x i) = ∑ i, b i * reprAt s L x i) :
    a = b := by
  have eq : (fun i => conj (a i * dim i)) = fun i => conj (b i * dim i) := by
    apply unique (s:=s) (L:=L)
    intro x
    simpa only [ev,reprAt,map_sum,map_mul,starRingEnd_self_apply,mul_assoc] using
      congrArg (fun r : ℂ => conj r) (h x)
  funext i
  have ne : (dim i : ℂ) ≠ 0 := by exact_mod_cast (dim_pos i).ne'
  exact mul_right_cancel₀ ne ((starRingEnd ℂ).injective (congrFun eq i))

def pull (M : Idx s L → Coef s L) (c : Coef s L) : Coef s L :=
  fun j => ∑ i, c i * M i j

theorem pull_ev (M : Idx s L → Coef s L) (c : Coef s L) {F : Arg → Arg}
    (h : ∀ i x, ev (M i) x = mon i (F x)) (x : Arg) :
    ev (pull M c) x = ev c (F x) := by
  unfold ev pull
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← h,ev,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem pull_tensor (M : Idx s L → Coef s L) (c d : Coef s L) :
    tensor c (pull M d) = ∑ i, tensor c (M i) * d i := by
  simp only [tensor,pull,mul_sum,sum_div,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pull_preserves (M : Idx s L → Coef s L) {F G : Arg → Arg}
    (h : ∀ i x, ev (M i) x = mon i (F x))
    (inverse : ∀ x, F (G x) = x)
    (adj₁ : ∀ x y, herm (G x).1 y.1 = herm x.1 (F y).1)
    (adj₂ : ∀ x y, herm (G x).2 y.2 = herm x.2 (F y).2)
    (c d : Coef s L) : tensor (pull M c) (pull M d) = tensor c d := by
  have repr (x : Arg) : pull M (reprAt s L x) = reprAt s L (G x) := by
    apply unique
    intro y
    rw [pull_ev M _ h, reprAt_ev, reprAt_ev, adj₁,adj₂]
  have coeff : (fun i => tensor (pull M c) (M i)) = fun i => conj (c i) / dim i := by
    apply agree_reprAt (s:=s) (L:=L)
    intro x
    rw [← pull_tensor,repr,tensor_reprAt,pull_ev M _ h,inverse,← tensor_reprAt]
    exact sum_congr rfl fun _ _ => by ring
  rw [pull_tensor]
  exact sum_congr rfl fun i _ => by rw [show tensor (pull M c) (M i) = _ from congrFun coeff i];ring

structure Unitary (F G : Arg → Arg) : Prop where
  inv : ∀ x, F (G x) = x
  adj₁ : ∀ x y, herm (G x).1 y.1 = herm x.1 (F y).1
  adj₂ : ∀ x y, herm (G x).2 y.2 = herm x.2 (F y).2
  z₁ : Has 1 0 (fun x => (F x).1.1)
  z₂ : Has 1 0 (fun x => (F x).1.2)
  b₁ : Has 0 1 (fun x => (F x).2.1)
  b₂ : Has 0 1 (fun x => (F x).2.2)

theorem Unitary.subst {F G : Arg → Arg} (h : Unitary F G) (i : Idx s L) :
    Has s L (fun x => mon i (F x)) := by
  have h₁ : i.1.val + (s-i.1.val) = s := by omega
  have h₂ : i.2.val + (L-i.2.val) = L := by omega
  simpa only [mon,power,Prod.fst_swap,Prod.snd_swap,one_mul,zero_mul,h₁,h₂,zero_add,add_zero]
    using ((h.z₂.pow i.1.val).mul (h.z₁.pow (s-i.1.val))).mul
      ((h.b₁.pow i.2.val).mul (h.b₂.pow (L-i.2.val)))

theorem Unitary.tensor_eq {F G : Arg → Arg} (h : Unitary F G) {a b c d : Coef s L}
    (first : ∀ x, ev a x = ev c (F x)) (second : ∀ x, ev b x = ev d (F x)) :
    tensor a b = tensor c d := by
  choose M hm using fun i : Idx s L => h.subst i
  have r (i) (x) := (hm i x).symm
  have q : a = pull M c := unique fun x => (first x).trans (pull_ev M _ r x).symm
  have u : b = pull M d := unique fun x => (second x).trans (pull_ev M _ r x).symm
  rw [q,u]
  exact pull_preserves M r h.inv h.adj₁ h.adj₂ c d

end D4.Spin
