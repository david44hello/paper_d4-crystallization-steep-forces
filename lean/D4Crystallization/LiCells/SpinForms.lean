-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PivotSums
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Complex.BigOperators

@[expose] public section

/-!
# Bihomogeneous binary forms

The two inputs are complex columns z and b. We use the powers of z₂ and
b₁ as indices. The other two powers follow from the bidegree. This makes
the specialization z₁ = b₂ = 1 faithful, including at the zero form.
-/

noncomputable section
namespace D4.Spin
open Finset
open scoped ComplexConjugate

abbrev Col := ℂ × ℂ
abbrev Arg := Col × Col
abbrev Idx (s L : ℕ) := Fin (s+1) × Fin (L+1)
abbrev Coef (s L : ℕ) := Idx s L → ℂ

variable {s L u v : ℕ}

def power (n : ℕ) (i : Fin (n+1)) (z : Col) : ℂ :=
  z.2^i.val * z.1^(n-i.val)

def mon (i : Idx s L) (x : Arg) : ℂ := power s i.1 x.1 * power L i.2 x.2.swap

def ev (c : Coef s L) (x : Arg) : ℂ := ∑ i, c i * mon i x

def Has (s L : ℕ) (f : Arg → ℂ) : Prop := ∃ c : Coef s L, ∀ x, f x = ev c x

private theorem uni {n : ℕ} {c : Fin (n+1) → ℂ}
    (zero : ∀ t : ℂ, (∑ i, c i * t^i.val) = 0) (j : Fin (n+1)) : c j = 0 := by
  open Polynomial in
    have hp : (∑ i, C (c i) * X^i.val : Polynomial ℂ) = 0 := by
      apply Polynomial.funext
      intro t
      simpa only [Polynomial.eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero]
        using zero t
    have h := congrArg (fun p : Polynomial ℂ => p.coeff j.val) hp
    simpa [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
      Fin.val_inj] using h

theorem uni₂ {c : Coef s L}
    (zero : ∀ x : Arg, ev c x = 0) : ∀ i, c i = 0 := by
  rintro ⟨j,p⟩
  apply uni (c:=fun k => c (j,k)) _ p
  intro b
  apply uni (c:=fun i => ∑ k, c (i,k) * b^k.val) _ j
  intro z
  specialize zero ((1,z),(b,1))
  simp only [ev,Fintype.sum_prod_type,mon,power,Prod.swap_prod_mk,one_pow,mul_one] at zero
  rw [← zero]
  simp only [sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

theorem unique {c d : Coef s L} (same : ∀ x, ev c x = ev d x) : c = d := by
  have h : ∀ x, ev (fun i => c i - d i) x = 0 := by
    intro x
    simpa only [ev,sub_mul,sum_sub_distrib] using sub_eq_zero.mpr (same x)
  exact funext fun i => sub_eq_zero.mp (uni₂ h i)

theorem Has.monomial (i : Idx s L) : Has s L (mon i) := by
  refine ⟨fun j => if j = i then 1 else 0, fun x => ?_⟩
  simp [ev]

theorem Has.one : Has 0 0 (fun _ => 1) := by
  have h := Has.monomial (s:=0) (L:=0) (0,0)
  unfold mon power at h
  simpa using h

theorem Has.z₁ : Has 1 0 (fun x => x.1.1) := by
  have h := Has.monomial (s:=1) (L:=0) (0,0)
  unfold mon power at h
  simpa using h

theorem Has.z₂ : Has 1 0 (fun x => x.1.2) := by
  have h := Has.monomial (s:=1) (L:=0) (1,0)
  unfold mon power at h
  simpa using h

theorem Has.b₁ : Has 0 1 (fun x => x.2.1) := by
  have h := Has.monomial (s:=0) (L:=1) (0,1)
  unfold mon power at h
  simpa using h

theorem Has.b₂ : Has 0 1 (fun x => x.2.2) := by
  have h := Has.monomial (s:=0) (L:=1) (0,0)
  unfold mon power at h
  simpa using h

variable {f g : Arg → ℂ}

theorem Has.scale (h : Has s L f) (a : ℂ) : Has s L (fun x => a*f x) := by
  obtain ⟨c,h⟩ := h
  exact ⟨fun i => a*c i, fun x => by simp only [h,ev,mul_sum,mul_assoc]⟩

theorem Has.add (h : Has s L f) (k : Has s L g) : Has s L (fun x => f x+g x) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,k⟩ := k
  exact ⟨fun i => c i+d i, fun x => by simp only [h,k,ev,add_mul,sum_add_distrib]⟩

theorem Has.sub (h : Has s L f) (k : Has s L g) : Has s L (fun x => f x-g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.scale (-1))

theorem Has.sum {α : Type*} (T : Finset α) {f : α → Arg → ℂ}
    (h : ∀ i, Has s L (f i)) : Has s L (fun x => ∑ i ∈ T, f i x) := by
  choose c hc using h
  refine ⟨fun j => ∑ i ∈ T, c i j, fun x => ?_⟩
  simp only [hc,ev,sum_mul]
  exact sum_comm

def append {a b : ℕ} (i : Fin (a+1)) (j : Fin (b+1)) : Fin (a+b+1) :=
  ⟨i.val+j.val,by omega⟩

theorem power_mul {a b : ℕ} (i : Fin (a+1)) (j : Fin (b+1)) (x : Col) :
    power a i x * power b j x = power (a+b) (append i j) x := by
  simp only [power,append,show a+b-(i.val+j.val)=a-i.val+(b-j.val) by omega,pow_add]
  ring

theorem Has.mul (h : Has s L f) (k : Has u v g) : Has (s+u) (L+v) (fun x => f x*g x) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,k⟩ := k
  simp only [h,k,ev,sum_mul_sum]
  apply Has.sum
  intro i
  apply Has.sum
  intro j
  have q : (fun x => c i * mon i x * (d j * mon j x)) =
      fun x => (c i*d j) * mon (append i.1 j.1,append i.2 j.2) x := by
    funext x
    simp only [mon,← power_mul]
    ring
  rw [q]
  exact (Has.monomial _).scale _

theorem Has.pow (h : Has s L f) (n : ℕ) : Has (s*n) (L*n) (fun x => (f x)^n) := by
  induction n with
  | zero => simpa only [mul_zero,pow_zero] using Has.one
  | succ n ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul h

end D4.Spin
