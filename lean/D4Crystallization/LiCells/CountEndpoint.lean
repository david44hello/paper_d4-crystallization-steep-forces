-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountBank

@[expose] public section

/-! The marked endpoint proof. At each endpoint only the common cap b₀
    is used. The sharper slack is signed after affine interpolation. -/
noncomputable section
namespace D4
namespace Block
open Finset

def triangle (c b t x y : ℝ) :=
  -1 ≤ t ∧ t ≤ c ∧ -1 ≤ x ∧ x ≤ b ∧ -1 ≤ y ∧ y ≤ b ∧ 0 ≤ Physical.det₃ t x y

def Draw.markSlack (u : Draw) (x y sx sy a : ℝ) :=
  (1+x)*(u.bound a - x)*sx + (1+y)*(u.bound a-y)*sy

lemma Draw.affine (u : Draw) (x y sx sy a : ℝ) :
    u.markSlack x y sx sy a =
      (1-a)*u.markSlack x y sx sy 0 + a*u.markSlack x y sx sy 1 := by
  unfold markSlack bound
  ring

theorem Draw.interpolate (u : Draw) {a x y sx sy left right V budget : ℝ}
    (na : 0 ≤ a) (ua : a ≤ 1)
    (lx : -1 ≤ x) (ly : -1 ≤ y) (hx : x ≤ u.bound a) (hy : y ≤ u.bound a)
    (px : 0 ≤ sx) (py : 0 ≤ sy)
    (z : left + u.markSlack x y sx sy 0 ≤ budget)
    (o : right + u.markSlack x y sx sy 1 ≤ budget + V) :
    (1-a)*left + a*right ≤ budget + a*V := by
  have l : 0 ≤ u.markSlack x y sx sy a := add_nonneg
    (mul_nonneg (mul_nonneg (by linarith only [lx]) (sub_nonneg.mpr hx)) px)
    (mul_nonneg (mul_nonneg (by linarith only [ly]) (sub_nonneg.mpr hy)) py)
  rw [affine] at l
  linarith only [l,mul_le_mul_of_nonneg_left z (sub_nonneg.mpr ua),mul_le_mul_of_nonneg_left o na]

/-- The edge (i,j) has cosine t. Its mixed cosines are x, y and
    the added spin contractions are mix and self. -/
def Draw.mixed (u : Draw) (mix self t x y a : ℝ) :=
  u.pivot false true t x y + u.pivot false true t y x +
  u.blend a x y t +
  (u.blend a x x 1 + a*u.pivot true true x x 1)/46 +
  (u.blend a y y 1 + a*u.pivot true true y y 1)/46 +
  (global u.free false true x + global u.free false true y)/23 +
  a*global u.free true true 1/552 + mix + a*self/276

def Draw.doubleMixed (u : Draw) (pair t x y : ℝ) :=
  u.pivot true true x y t + global u.free true true t/24 + pair/12

theorem Draw.mixEq (u : Draw) (mix self t x y a : ℝ) :
    u.mixed mix self t x y a =
      (1-a)*u.mixed mix self t x y 0 + a*u.mixed mix self t x y 1 := by
  unfold mixed blend
  ring

theorem Draw.fromEndpoints (u : Draw) {mix self t x y a V budget : ℝ}
    (na : 0 ≤ a) (ua : a ≤ 1)
    (lt : -1 ≤ t) (ht : t ≤ u.c)
    (lx : -1 ≤ x) (ly : -1 ≤ y) (hx : x ≤ u.bound a) (hy : y ≤ u.bound a)
    (gram : 0 ≤ Physical.det₃ t x y)
    (rows : triangle u.c u.b₀ t x y →
       ∃ sx sy, 0 ≤ sx ∧ 0 ≤ sy ∧
         u.mixed mix self t x y 0 + u.markSlack x y sx sy 0 ≤ budget ∧
         u.mixed mix self t x y 1 + u.markSlack x y sx sy 1 ≤ budget + V) :
    u.mixed mix self t x y a ≤ budget + a*V := by
  obtain ⟨sx,sy,px,py,z,o⟩ := rows ⟨lt,ht,lx,hx.trans (u.bound_le na),ly,hy.trans (u.bound_le na),gram⟩
  rw [mixEq]
  exact u.interpolate na ua lx ly hx hy px py z o

lemma Draw.pivotSymm (u : Draw) (a b : Bool) (x y t : ℝ) :
    u.pivot a b x y t = u.pivot b a y x t := transverse_symm _ _ _ _ _ _ _ _ _

lemma Draw.blendSymm (u : Draw) (a x y t : ℝ) :
    u.blend a x y t = u.blend a y x t := by
  unfold blend aux
  rw [transverse_symm _ u.outer₀ _ _ _ _ x y t,transverse_symm _ u.outer₁ _ _ _ _ x y t]

end Block
end D4
