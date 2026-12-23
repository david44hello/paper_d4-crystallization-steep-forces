-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinRecurrence

@[expose] public section

/-!
# Reading spinor coefficients from the two-variable slice

Set z₁=b₂=1 and z₂=t z, b₁=t. The coefficient of zʳtⁿ in this section
is exactly the original coefficient with indices r and n-r.
-/

noncomputable section
namespace D4.Spin
open Polynomial Finset
open scoped ComplexConjugate
variable {s L : ℕ}

def args (z t : ℂ) : Arg := ((1,t*z),(t,1))

def sliced (c : Coef s L) (z : ℂ) : ℂ[X] :=
  ∑ i, C (c i * z^i.1.val) * X^(i.1.val+i.2.val)

def slice (c : Coef s L) (n : ℕ) : ℂ[X] :=
  ∑ i, if i.1.val+i.2.val = n then C (c i) * X^i.1.val else 0

theorem sliced_eval (c : Coef s L) (z t : ℂ) :
    (sliced c z).eval t = ev c (args z t) := by
  simp only [sliced,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    ev,mon,power,args,Prod.swap_prod_mk,mul_pow,one_pow,pow_add]
  exact sum_congr rfl fun i _ => by ring

theorem slice_eval (c : Coef s L) (n : ℕ) (z : ℂ) :
    (slice c n).eval z = (sliced c z).coeff n := by
  simp only [slice,sliced,eval_finsetSum,finsetSum_coeff,coeff_C_mul_X_pow]
  apply sum_congr rfl
  intro i _
  by_cases g : i.1.val+i.2.val=n
  · simp [g]
  · simp [g,Ne.symm g]

theorem slice_coeff (c : Coef s L) (i : Idx s L) :
    (slice c (i.1.val+i.2.val)).coeff i.1.val = c i := by
  rw [slice,finsetSum_coeff,sum_eq_single i]
  · simp
  · intro j _ ne
    split
    · rename_i eq
      have diff : i.1.val ≠ j.1.val := by
        intro same
        exact ne (Prod.ext (Fin.ext same.symm) (Fin.ext (by omega)))
      simp [diff]
    · simp
  · simp

def diag (m : ℕ) (r : Fin (s+1)) : Idx s (2*m+s) :=
  (r,⟨m+s-r.val,by omega⟩)

theorem diag_sum (m : ℕ) (r : Fin (s+1)) :
    (diag m r).1.val + (diag m r).2.val = m+s := by simp only [diag];omega

theorem diag_coeff (m : ℕ) (c : Coef s (2*m+s)) (r : Fin (s+1)) :
    (slice c (m+s)).coeff r.val = c (diag m r) := by
  have h := slice_coeff c (diag m r)
  rw [diag_sum] at h
  exact h

def refPoly (m : ℕ) (i : Fin (s+1)) : ℂ[X] :=
  C ((2*Complex.I)^m * (-Complex.I)^i.val) * (1+X)^(s-i.val) * (1-X)^i.val

theorem ref_eval (m : ℕ) (i : Fin (s+1)) (z t : ℂ) :
    form m i refFrame (args z t) = (refPoly m i).eval z * t^(m+s) := by
  have p : q e₁ = (1,0) := by apply Prod.ext <;> apply Complex.ext <;> simp [q,e₁,vec]
  have r : q e₂ = (-Complex.I,0) := by apply Prod.ext <;> apply Complex.ext <;> simp [q,e₂,vec]
  have l : act (q e₁) (t,1) = (t,1) := by simp [p,act]
  have h : act (q e₂) (t,1) = (-Complex.I*t,Complex.I) := by simp [r,act]
  have a : det (t,1) (-Complex.I*t,Complex.I) = 2*Complex.I*t := by simp only [det];ring
  have b : lin (1,t*z) (t,1) = (1+z)*t := by simp only [lin];ring
  have d : lin (1,t*z) (-Complex.I*t,Complex.I) = (-Complex.I)*(1-z)*t := by
    simp only [lin];ring
  have power : t^(m+s) = t^m*(t^(s-i.val)*t^i.val) := by
    rw [← pow_add,← pow_add,show m+(s-i.val+i.val)=m+s by omega]
  simp only [form,refFrame,args,l,h,a,b,d,refPoly,eval_mul,eval_C,eval_pow,eval_X,
    eval_add,eval_sub,eval_one,power,mul_pow]
  ring

theorem ref_slice (m : ℕ) (i : Fin (s+1)) (n : ℕ) :
    slice (feature m i refFrame) n = if n=m+s then refPoly m i else 0 := by
  apply Polynomial.funext
  intro z
  have u : sliced (feature m i refFrame) z = C ((refPoly m i).eval z) * X^(m+s) := by
    apply Polynomial.funext
    intro t
    rw [sliced_eval,feature_ev,ref_eval,eval_mul,eval_C,eval_pow,eval_X]
  rw [slice_eval,u,coeff_C_mul_X_pow]
  split <;> simp

theorem ref_coeff (m : ℕ) (i : Fin (s+1)) (r : Idx s (2*m+s)) :
    feature m i refFrame r = if r.1.val+r.2.val = m+s then
      (refPoly m i).coeff r.1.val else 0 := by
  rw [← slice_coeff (feature m i refFrame) r,ref_slice]
  split <;> simp

theorem tensor_diag (m : ℕ) (i : Fin (s+1)) (c : Coef s (2*m+s)) :
    tensor (feature m i refFrame) c =
      ∑ r : Fin (s+1), conj ((refPoly m i).coeff r.val) *
        (slice c (m+s)).coeff r.val / dim (diag m r) := by
  rw [tensor,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  rw [sum_eq_single (diag m r).2]
  · rw [ref_coeff,diag_coeff]
    change conj (if (diag m r).1.val + (diag m r).2.val = m+s then
        (refPoly m i).coeff r.val else 0) * c (diag m r) / dim (diag m r) = _
    rw [diag_sum,if_pos rfl]
  · intro p _ ne
    have g : r.val+p.val ≠ m+s := by
      intro e
      exact ne (Fin.ext (by simp only [diag];omega))
    simp [ref_coeff,g]
  · simp

end D4.Spin
