-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountMarked

@[expose] public section

/-! Signed price floor from a rational zonal minorant and a pointwise
    residual bound on the closed angular interval. -/
noncomputable section
namespace D4
namespace Short
open Finset
variable {ι : Type*} {S P : Finset ι} {t : ι → ι → ℝ}

theorem Positive.sub (p : Positive S t) (s : P ⊆ S) : Positive P t := by
  classical
  intro n a
  have g := p n (fun i => if i ∈ P then a i else 0)
  have eq (f : ι → ℝ) : (∑ i ∈ S, if i ∈ P then f i else 0) = ∑ i ∈ P, f i := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr s]
  simpa only [ite_mul,mul_ite,zero_mul,mul_zero,eq,sum_ite_irrel,sum_const_zero] using g

variable [DecidableEq ι]

theorem priceFloor {v p : ℝ → ℝ} {v₀ c : ℝ}
    (n : P.card = 24) (diag : ∀ i ∈ P, t i i = 1)
    (lo : ∀ i ∈ P, ∀ j ∈ P, -1 ≤ t i j) (cap : between P t c)
    (pos : 0 ≤ harm P t p)
    (minorant : ∀ x : ℝ, -1 ≤ x → x ≤ c → v₀/276 + (p x+p 1/23) ≤ v x) :
    Marked.Floor P t v v₀ := by
  have h := sum_le_sum (s:=P) fun i hi => sum_le_sum (s:=P.erase i) fun j hj =>
    minorant (t i j) (lo i hi j (mem_erase.mp hj).2)
      (cap i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
  have z : (∑ i ∈ P, ∑ _j ∈ P.erase i, v₀/276) = 2*v₀ := by
    calc
      _ = ∑ _i ∈ P, 23*(v₀/276) := sum_congr rfl fun i hi => by
        rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,n]
        norm_num
      _ = _ := by rw [sum_const,nsmul_eq_mul,n]; norm_num; ring
  rw [show (∑ i ∈ P, ∑ j ∈ P.erase i, (v₀/276 + (p (t i j)+p 1/23))) =
    (∑ i ∈ P, ∑ _j ∈ P.erase i, v₀/276) +
    (∑ i ∈ P, ∑ j ∈ P.erase i, (p (t i j)+p 1/23)) from by
      simp only [sum_add_distrib],z,Angular.offHarm n diag] at h
  exact (le_add_of_nonneg_right pos).trans h

def T : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => 2*x*T (n+1) x - T n x

theorem T_zero (x : ℝ) : T 0 x = 1 := by rw [T]
theorem T_one (x : ℝ) : T 1 x = x := by rw [T]
theorem T_step (n : ℕ) (x : ℝ) : T (n+2) x = 2*x*T (n+1) x - T n x := by rw [T]

def unit (c x : ℝ) := 2*(x+1)/(c+1) - 1

end Short
end D4
