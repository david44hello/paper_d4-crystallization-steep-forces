-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerPair
public import D4Crystallization.LiCells.LowerWedgeModel

@[expose] public section

/-! The centre plane and normal circle of three distinct sites.
Paper: three sites, `cells:wedge` and `signs:low`. -/
noncomputable section
namespace D4.Cell
open Set Metric Real Lower
open scoped Classical RealInnerProductSpace

structure Triangle (S : Finset E) (p q u c : E) (r : ℝ) : Prop where
  sites : S = {p,q,u}
  pq : p ≠ q
  pu : p ≠ u
  qu : q ≠ u
  pack : (S : Set E).Pairwise (fun p q => 2 ≤ dist p q)
  centre : Centre S c r

namespace Triangle
variable {S : Finset E} {p q u c : E} {r : ℝ} (T : Triangle S p q u c r)
include T

theorem left : p ∈ S := by rw [T.sites]; simp
theorem right : q ∈ S := by rw [T.sites]; simp
theorem other : u ∈ S := by rw [T.sites]; simp

theorem swap : Triangle S q p u c r :=
  ⟨by rw [T.sites,Finset.insert_comm],T.pq.symm,T.qu,T.pu,T.pack,T.centre⟩

theorem turn : Triangle S p u q c r :=
  ⟨by rw [T.sites,Finset.pair_comm q u],T.pu,T.pq,T.qu.symm,T.pack,T.centre⟩

theorem next : Triangle S q u p c r := T.swap.turn

theorem sep : 2 ≤ dist p q := T.pack T.left T.right T.pq

theorem neg : ⟪p-c,q-c⟫ < 0 := obtuse
  ((T.centre.eqdist _ T.left).trans_lt T.centre.small)
  ((T.centre.eqdist _ T.right).trans_lt T.centre.small) T.sep

theorem sum {α : Type*} [AddCommMonoid α] (w : E → α) :
    ∑ x ∈ S, w x = w p + (w q + w u) := by
  rw [T.sites]
  simp [T.pq,T.pu,T.qu]

theorem short {h : ℝ} (d : dist p q = 2*h) : h < r := by
  have e := dist_inner c p q
  rw [T.centre.eqdist p T.left,T.centre.eqdist q T.right,d] at e
  have m : p-c + (q-c) ≠ 0 := by
    intro k
    have a := T.turn.neg
    have b := T.next.neg
    rw [eq_neg_of_add_eq_zero_left k, inner_neg_left] at a
    linarith
  have n := sq_pos_of_pos (norm_pos_iff.mpr m)
  rw [norm_add_sq_real, ← dist_eq_norm, ← dist_eq_norm, dist_comm p c,dist_comm q c,
    T.centre.eqdist p T.left,T.centre.eqdist q T.right] at n
  nlinarith only [n,e,T.centre.nonneg]

theorem normalPerp {z x : E} (hz : z ∈ normal S) (hx : x ∈ S) : ⟪x-c,z-c⟫ = 0 := by
  have a := pyth T.centre.mem T.centre.eqdist hz
  have e := dist_inner c x z
  rw [T.centre.eqdist x hx,dist_comm x z, hz x hx] at e
  linarith

theorem normalExt {z : E} (hp : dist z p = √2) (hq : dist z q = √2)
    (hc : dist z c ^ 2 = 2-r^2) : z ∈ normal S := by
  have d : ∀ x ∈ S, 2 * ⟪x-c,z-c⟫ = 2 - dist z x ^ 2 := by
    intro x hx
    rw [dist_inner, T.centre.eqdist x hx, dist_comm c z, hc, dist_comm x z]
    ring
  have a := d p T.left
  have b := d q T.right
  rw [hp, sq_sqrt (by norm_num)] at a
  rw [hq, sq_sqrt (by norm_num)] at b
  have ap : ⟪p-c,z-c⟫ = 0 := by linarith
  have aq : ⟪q-c,z-c⟫ = 0 := by linarith
  obtain ⟨w,hw,hs,hv⟩ := T.centre.interior
  have e := congrArg (fun v : E => ⟪v,z-c⟫) (balanced hs hv)
  rw [T.sum] at e
  simp only [inner_add_left,real_inner_smul_left,ap,aq,mul_zero,zero_add,inner_zero_left] at e
  have au := (mul_eq_zero.mp e).resolve_left (hw u T.other).ne'
  have c' := d u T.other
  rw [au] at c'
  have du : dist z u = √2 := by
    apply (sq_eq_sq₀ dist_nonneg (sqrt_nonneg _)).mp
    rw [sq_sqrt (by norm_num)]
    linarith
  intro x hx
  rw [T.sites] at hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl <;> assumption

theorem sideFrame {h : ℝ} (d : dist p q = 2*h) : Nonempty (EdgeFrame p q h) :=
  EdgeFrame.make (by linarith [T.sep]) ((T.short d).trans T.centre.small) d

end Triangle
end D4.Cell
