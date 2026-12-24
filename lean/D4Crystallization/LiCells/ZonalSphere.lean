-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ZonalRecurrence
public import D4Crystallization.LiCells.PhysicalStar
public import D4Crystallization.LiCells.FourZonal

@[expose] public section

/-! Unit-sphere specializations of the positive homogeneous kernels. -/

noncomputable section
namespace D4
namespace Zonal
open Finset
open scoped RealInnerProductSpace

variable {d : ℕ}
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
def raw (u : Euc d) : V d := fun i => u i

theorem xy_real (u v : Euc d) : xy (raw u) (raw v) = ⟪u,v⟫ := by
  rw [PiLp.inner_apply]
  unfold xy raw
  refine sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem len_real (u : Euc d) : len (raw u) = ‖u‖^2 := by
  rw [len,xy_real,real_inner_self_eq_norm_sq]

theorem sphere_positive {ι : Type*} (S : Finset ι) (u : ι → Euc d)
    (hd : 3 ≤ d) (n : ℕ) (p : ℝ → ℝ)
    (h : ∀ x y : V d, len x = 1 → len y = 1 → (H d n).v x y = p (xy x y))
    (one : ∀ i ∈ S, ‖u i‖ = 1) (a : ι → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, a i * a j * p ⟪u i,u j⟫ := by
  apply (H_gram hd n).weighted S (fun i => raw (u i)) a |>.trans
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [h _ _ (by rw [len_real,one i hi,one_pow])
    (by rw [len_real,one j hj,one_pow]), xy_real]

theorem legendre_two (x y : V 3) (hx : len x = 1) (hy : len y = 1) :
    (H 3 2).v x y = p₂ (xy x y) := by
  have e := H_recur (d:=3) (by decide) 1 x y
  rw [hx,hy] at e
  change (3+2*(1:ℕ)-2)*(xy x y*xy x y) - (1:ℕ)*(1*1*1) =
    (3+(1:ℕ)-2)*(H 3 2).v x y at e
  unfold p₂
  push_cast at e
  linarith only [e]

theorem legendre_three (x y : V 3) (hx : len x = 1) (hy : len y = 1) :
    (H 3 3).v x y = p₃ (xy x y) := by
  have e := H_recur (d:=3) (by decide) 2 x y
  rw [hx,hy,legendre_two x y hx hy] at e
  have eq : (H 3 (2-1)).v x y = xy x y := rfl
  rw [eq] at e
  unfold p₂ at e
  unfold p₃
  push_cast at e
  linarith only [e]

theorem legendre_four (x y : V 3) (hx : len x = 1) (hy : len y = 1) :
    (H 3 4).v x y = p₄ (xy x y) := by
  have e := H_recur (d:=3) (by decide) 3 x y
  rw [hx,hy,legendre_three x y hx hy,show (3-1:ℕ)=2 from rfl,legendre_two x y hx hy] at e
  unfold p₂ p₃ at e
  unfold p₄
  push_cast at e
  linarith only [e]

theorem transverse_harm {ι : Type*} (S : Finset ι) (u : ι → Euc 3)
    (one : ∀ i ∈ S, ‖u i‖ = 1) :
    let s := fun i j => ⟪u i,u j⟫
    0 ≤ harm S s id ∧ 0 ≤ harm S s p₂ ∧ 0 ≤ harm S s p₃ ∧ 0 ≤ harm S s p₄ := by
  have ok (n : ℕ) (p : ℝ → ℝ)
      (h : ∀ x y : V 3, len x = 1 → len y = 1 → (H 3 n).v x y = p (xy x y)) :
      0 ≤ harm S (fun i j => ⟪u i,u j⟫) p := by
    simpa only [harm,one_mul] using sphere_positive S u le_rfl n p h one (fun _ => 1)
  exact ⟨ok 1 id (fun _ _ _ _ => rfl),ok 2 p₂ legendre_two,
    ok 3 p₃ legendre_three,ok 4 p₄ legendre_four⟩

theorem chebyshev (n : ℕ) (x y : V 4) (hx : len x = 1) (hy : len y = 1) :
    (H 4 n).v x y = Short.zonal n (xy x y) := by
  have h (k : ℕ) : ((k:ℝ)+1)*(H 4 k).v x y = Short.U k (xy x y) := by
    induction k using Nat.twoStepInduction with
    | zero => simp [H,Jet.scalar,Short.U_zero]
    | one => norm_num [H,Jet.bil,Short.U_one]
    | more m ha hb =>
      rw [Short.U_step,← ha,← hb]
      have r := H_recur (d:=4) (by decide) (m+1) x y
      rw [hx,hy,Nat.add_sub_cancel] at r
      push_cast at r ⊢
      linarith only [r]
  unfold Short.zonal
  rw [← h, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

end Zonal

namespace Physical
open scoped RealInnerProductSpace

theorem zonal_pos {ι : Type*} (S : Finset ι) (u : ι → E)
    (unit : ∀ i ∈ S, ‖u i‖ = 1) :
    Short.Positive S (fun i j => ⟪u i,u j⟫) :=
  fun n a => Zonal.sphere_positive S u (by decide) n (Short.zonal n)
    (Zonal.chebyshev n) unit a

end Physical

end D4
