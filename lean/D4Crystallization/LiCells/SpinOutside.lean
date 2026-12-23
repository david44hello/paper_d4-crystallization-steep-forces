-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountEndpoint

@[expose] public section

/-!
# Exact exclusions for a closed three-cosine box

The two angular exclusions of Bounds.hpp follow directly from the Gram
determinant. They need no evaluation of an inverse trigonometric function.
The accepted corner inequalities are strict, preserving singular faces.
-/

namespace D4.Six.Box
open Physical

structure Span where
  lo : ℚ
  hi : ℚ

def Span.mid (s : Span) := (s.lo+s.hi)/2
def Span.left (s : Span) : Span := ⟨s.lo,s.mid⟩
def Span.right (s : Span) : Span := ⟨s.mid,s.hi⟩

def below (h u v : ℚ) : Bool :=
  decide (0 < u+v ∧ h < u*v ∧ (1-u*u)*(1-v*v) < (u*v-h)^2)

def dropFirst (I J K : Span) :=
  below I.hi J.lo K.lo || below I.hi (-J.hi) (-K.hi)

def outside (I J K : Span) := dropFirst I J K || dropFirst J K I || dropFirst K I J

noncomputable section

variable {x y z h u v : ℝ}

theorem slope (xl : -1 ≤ x) (xh : x ≤ 1) (vh : v ≤ 1)
    (sum : 0 < u+v) (low : x < u*v) (bad : det₃ x u v < 0) : 0 ≤ u-x*v := by
  by_contra! hn
  have vp : 0 < v := by
    by_contra! hv
    nlinarith only [sum,hn,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+x by linarith) hv]
  have less : u < v := by
    linarith only [hn,mul_le_mul_of_nonneg_right xh vp.le]
  have unit : 0 ≤ 1-v^2 := by nlinarith only [vp,vh]
  have pos : 0 < v*(u*v-x) := mul_pos vp (sub_pos.mpr low)
  have gap : v*(u*v-x) < -u*(1-v^2) := by linarith only [hn]
  have sq := mul_pos (sub_pos.mpr gap) (add_pos (pos.trans gap) pos)
  have neg := mul_neg_of_pos_of_neg (sq_pos_of_pos vp) bad
  have plus := mul_nonneg (mul_nonneg (sub_nonneg.mpr less.le) sum.le) unit
  unfold det₃ at neg
  nlinarith only [sq,neg,plus]

theorem corner (xl : -1 ≤ x) (xh : x ≤ 1) (yh : y ≤ 1) (zh : z ≤ 1)
    (legal : 0 ≤ det₃ x y z) (hx : x ≤ h) (hy : u ≤ y) (hz : v ≤ z)
    (sum : 0 < u+v) (low : h < u*v) (square : (1-u*u)*(1-v*v) < (u*v-h)^2) :
    False := by
  have belowx := hx.trans_lt low
  have bad : det₃ x u v < 0 := by
    unfold det₃
    nlinarith only [square,mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ 2*u*v-x-h by linarith only [hx,low])]
  have bad' : det₃ x v u < 0 := by
    unfold det₃ at bad ⊢
    linarith only [bad]
  have a := mul_nonneg (slope xl xh (hz.trans zh) sum belowx bad) (sub_nonneg.mpr hy)
  have b := mul_nonneg (slope xl xh (hy.trans yh) (by rwa [add_comm])
    (by rwa [mul_comm]) bad') (sub_nonneg.mpr hz)
  have c := mul_nonneg (sub_nonneg.mpr xh)
    (mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz))
  unfold det₃ at bad legal
  nlinarith only [bad,legal,a,b,c,sq_nonneg ((y-u)-(z-v))]

def Legal (x y z : ℝ) : Prop :=
  -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧ -1 ≤ z ∧ z ≤ 1 ∧ 0 ≤ det₃ x y z

def Span.has (I : Span) (x : ℝ) := (I.lo:ℝ) ≤ x ∧ x ≤ I.hi

theorem Legal.rotate (g : Legal x y z) : Legal y z x := by
  refine ⟨g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,g.1,g.2.1,?_⟩
  exact g.2.2.2.2.2.2.trans (le_of_eq (by unfold det₃; ring))

theorem Legal.flip (g : Legal x y z) : Legal x (-y) (-z) := by
  obtain ⟨a,b,c,d,e,f,k⟩ := g
  refine ⟨a,b,by linarith,by linarith,by linarith,by linarith,?_⟩
  exact k.trans (le_of_eq (by unfold det₃; ring))

theorem Legal.below_false (g : Legal x y z) {a b c : ℚ}
    (hx : x ≤ (a:ℝ)) (hy : (b:ℝ) ≤ y) (hz : (c:ℝ) ≤ z) : below a b c = false := by
  by_contra! bad
  simp only [Bool.not_eq_false,below,decide_eq_true_eq] at bad
  obtain ⟨xl,xh,_,yh,_,zh,ok⟩ := g
  exact corner xl xh yh zh ok hx hy hz (by exact_mod_cast bad.1)
    (by exact_mod_cast bad.2.1) (by exact_mod_cast bad.2.2)

variable {I J K : Span}

theorem Legal.first (g : Legal x y z) (a : I.has x) (b : J.has y) (c : K.has z) :
    dropFirst I J K = false := by
  rw [dropFirst,g.below_false a.2 b.1 c.1,
    g.flip.below_false (b:=-J.hi) (c:=-K.hi) a.2
      (by rw [Rat.cast_neg]; exact neg_le_neg b.2)
      (by rw [Rat.cast_neg]; exact neg_le_neg c.2)]
  rfl

theorem Legal.inside (g : Legal x y z) (a : I.has x) (b : J.has y) (c : K.has z) :
    outside I J K = false := by
  rw [outside,g.first a b c,g.rotate.first b c a,g.rotate.rotate.first c a b]
  rfl

end
end D4.Six.Box
