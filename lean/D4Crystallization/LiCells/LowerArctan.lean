-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
Derivative comparison for the cubic two- and three-site signs.
The functions in the statement are explicit real functions.
The only numerical input is the bound 157/50 < π.
Paper: the rational inequality for one to three sites, `cells:lower`.
-/
noncomputable section
namespace D4.Lower
open Real

theorem increase {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, 0 ≤ g t) (x : ℝ) (hx : 0 ≤ x) : f 0 ≤ f x :=
  monotone_of_hasDerivAt_nonneg h hg hx

/-- The value 157/50 used for π in the positive terms, from Mathlib's `Real.pi_gt_d2`. -/
theorem piBound : (157:ℝ)/50 < π := by
  have := pi_gt_d2
  norm_num at this ⊢
  linarith

def den (c Y Z : ℝ) : ℝ := (1+c*Y)*(1+c*Z)
def num (c Y Z : ℝ) : ℝ := 3+c*(Y+Z)-c^2*Y*Z

def rule (Y Z : ℝ) : ℝ := 16/525 + (81/350) / den (5/9) Y Z + (1/14) / den 1 Y Z
def drule (Y Z : ℝ) : ℝ :=
  48/525 + (81/350) * num (5/9) Y Z / den (5/9) Y Z ^ 2 +
    (1/14) * num 1 Y Z / den 1 Y Z ^ 2

theorem denPos {c Y Z : ℝ} (hc : 0 ≤ c) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    0 < den c Y Z := by
  unfold den
  positivity

theorem derived {c : ℝ} (hc : 0 ≤ c) (x b : ℝ) :
    HasDerivAt (fun t => t^3 / den c (t^2) (b^2*t^2))
      (x^2 * num c (x^2) (b^2*x^2) / den c (x^2) (b^2*x^2) ^ 2) x := by
  have dn := denPos hc (sq_nonneg x) (show 0 ≤ b^2*x^2 by positivity)
  have h := (hasDerivAt_id' x).pow 2
  have j := ((h.const_mul c).const_add 1).mul (((h.const_mul (b^2)).const_mul c).const_add 1)
  convert ((hasDerivAt_id' x).pow 3).div j dn.ne' using 1 <;> try rfl
  simp only [Pi.mul_apply, Pi.pow_apply]
  unfold num den
  ring

theorem ruleDeriv (x b : ℝ) :
    HasDerivAt (fun t => t^3 * rule (t^2) (b^2*t^2))
      (x^2 * drule (x^2) (b^2*x^2)) x := by
  have h := (((hasDerivAt_id' x).pow 3).const_mul (16/525)).add
    ((derived (c:=5/9) (by norm_num) x b).const_mul (81/350))
  convert h.add ((derived (c:=1) (by norm_num) x b).const_mul (1/14)) using 1 <;> try rfl
  · ext t
    simp only [Pi.add_apply, Pi.pow_apply]
    unfold rule
    ring
  · unfold drule
    ring

set_option maxHeartbeats 1400000 in
theorem ruleSign (Y Z : ℝ) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    1 / den 1 Y Z ≤ drule Y Z := by
  have d := denPos (c:=1) (by norm_num) hY hZ
  have k := denPos (c:=5/9) (by norm_num) hY hZ
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < (45927:ℝ) * den 1 Y Z ^ 2 *
      den (5/9) Y Z ^ 2 by positivity)
  rw [show (drule Y Z - 1 / den 1 Y Z) *
      (45927 * den 1 Y Z ^ 2 * den (5/9) Y Z ^ 2) =
      1296*(Y^4+Y^3*Z+Y^2*Z^2+Y*Z^3+Z^4) +
      4032*(Y^4*Z+Y^3*Z^2+Y^2*Z^3+Y*Z^4) +
      4576*(Y^4*Z^2+Y^3*Z^3+Y^2*Z^4) +
      2240*(Y^4*Z^3+Y^3*Z^4) + 400*Y^4*Z^4 by
    unfold drule
    field_simp
    unfold den num
    ring]
  positivity

theorem compared {A : ℝ} (hA : 0 ≤ A) (x b : ℝ) (hx : 0 ≤ x) (f : ℝ → ℝ) (zero : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (A * (t^2 * (1 / den 1 (t^2) (b^2*t^2)))) t) :
    f x ≤ A * (x^3 * rule (x^2) (b^2*x^2)) := by
  have d := increase (f := fun t => A * (t^3 * rule (t^2) (b^2*t^2)) - f t)
    (g := fun t => A * (t^2 * drule (t^2) (b^2*t^2)) -
      A * (t^2 * (1 / den 1 (t^2) (b^2*t^2))))
    (fun t => ((ruleDeriv t b).const_mul A).sub (hd t))
    (fun t => sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ruleSign (t^2) (b^2*t^2) (sq_nonneg _) (by positivity))
        (sq_nonneg t)) hA)) x hx
  simpa [zero, sub_nonneg] using d

theorem threeAngle {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (h1 : b ≤ 1) :
    arctan (b*x) - b * arctan x ≤
      b * (1-b^2) * (x^3 * rule (x^2) (b^2*x^2)) := by
  have p : 0 ≤ 1-b^2 := by nlinarith
  refine compared (by positivity) x b hx (fun t => arctan (b*t) - b * arctan t)
    (by simp) ?_
  intro t
  convert ((hasDerivAt_id' t).const_mul b).arctan.sub
    ((hasDerivAt_arctan t).const_mul b) using 1 <;> try rfl
  unfold den
  rw [mul_pow]
  field_simp
  ring

theorem twoAngle {x : ℝ} (hx : 0 ≤ x) :
    arctan x - x / (1+x^2) ≤ 2 * (x^3 * rule (x^2) (1^2*x^2)) := by
  refine compared (by norm_num) x 1 hx (fun t => arctan t - t/(1+t^2)) (by simp) ?_
  intro t
  convert (hasDerivAt_arctan t).sub
    ((hasDerivAt_id' t).div (((hasDerivAt_id' t).pow 2).const_add 1)
      (by change 1+t^2 ≠ 0; positivity)) using 1 <;> try rfl
  simp only [Pi.pow_apply, den, one_pow, one_mul]
  field_simp
  ring

end D4.Lower
