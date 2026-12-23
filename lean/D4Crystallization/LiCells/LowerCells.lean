-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerPositive

@[expose] public section

/-!
Cubic Marchal full-cell signs for the two- and three-site closed formulas.
The geometric volume and angle identities themselves are outside this file.
Paper: the rational inequality for one to three sites, `cells:lower`.
-/
noncomputable section
namespace D4.Lower
open Real

def weight (t : ℝ) : ℝ := ((2*√2-2*√2*cos t)/(2*√2-2))^3

theorem weightCoefficient {a y : ℝ} (ha : 1 < a) (ha2 : a^2 = 2)
    (hy : 1 ≤ y) (hya : y ≤ a) :
    4 ≤ (2+a)^3 * y / (1+y)^3 := by
  have a0 : 0 < a := by linarith
  have y0 : 0 < y := by linarith
  have h : 0 ≤ 3*a*y + a*y*(a+y)-1 := by
    have t : 1 ≤ a*y := one_le_mul_of_one_le_of_one_le ha.le hy
    linarith only [t, show 0 ≤ a*y*(a+y) by positivity]
  apply (le_div_iff₀ (by positivity : 0 < (1+y)^3)).mpr
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ a0
  rw [show a * ((2+a)^3*y-4*(1+y)^3) =
    y*(a^2-2)*(a^2+2*a+2) + 4*(a-y)*(3*a*y+a*y*(a+y)-1) by ring, ha2]
  simpa using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sub_nonneg.mpr hya)) h

theorem radialRatio {a y x : ℝ} (ha : 1 < a) (ha2 : a^2 = 2)
    (hy : 1 ≤ y) (hy2 : y^2 = 1+x^2) :
    (2*a-2*a*(1/y))/(2*a-2) = (2+a)*x^2/(y*(1+y)) := by
  have a0 : 0 < 2*a-2 := by linarith
  have y0 : 0 < y := by linarith
  have e : (2+a)*(2*a-2)=2*a := by nlinarith
  rw [show x^2 = (y-1)*(y+1) by nlinarith]
  apply (div_eq_div_iff a0.ne' (by positivity)).mpr
  field_simp
  linear_combination -(y-1)*(y+1)/2 * e

theorem weightBound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    4*x^6 ≤ weight (arctan x) * (1+x^2)^2 := by
  let y := √(1+x^2)
  have a2 : (√2)^2 = (2:ℝ) := sq_sqrt (by norm_num)
  have a1 : 1 < √2 := by nlinarith [sqrt_nonneg 2]
  have hy2 : y^2 = 1+x^2 := sq_sqrt (by positivity)
  have hy0 : 0 ≤ y := sqrt_nonneg _
  have hy : 1 ≤ y := by nlinarith
  have hya : y ≤ √2 := by nlinarith
  have yp : 0 < y := by linarith
  unfold weight
  rw [cos_arctan, radialRatio a1 a2 hy hy2, ← hy2]
  calc
    _ ≤ (2+√2)^3*y/(1+y)^3*x^6 :=
      mul_le_mul_of_nonneg_right (weightCoefficient a1 a2 hy hya) (by positivity)
    _ = _ := by field_simp

def part (x b w f : ℝ) : ℝ :=
  (2*π/3)*b*(x^3/(1+x^2)^2) - (12/π)*f + w/(6*(1+b))

theorem partPositive {x b w f : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (hw : 4*x^6 ≤ w*(1+x^2)^2)
    (hf : f ≤ b*(x^3*rule (x^2) (b^2*x^2))) :
    0 < part x b w f := by
  have hp := piPositive hx hx' hb hb'
  have hw' := sub_nonneg.mpr hw
  have hf' := sub_nonneg.mpr hf
  have hπ := pi_pos
  rw [show part x b w f =
      2*x^3*goal π x b/(3*π*(1+b)*(1+x^2)^2) +
      (12/π)*(b*(x^3*rule (x^2) (b^2*x^2))-f) +
      (w*(1+x^2)^2-4*x^6)/(6*(1+b)*(1+x^2)^2) by
    unfold part goal
    field_simp
    ring]
  positivity

theorem tangentParameters {t : ℝ} (ht : 0 < t) (ht' : t ≤ π/4) :
    0 < tan t ∧ tan t ≤ 1 ∧ arctan (tan t) = t := by
  have h : t < π/2 := by linarith [pi_pos]
  have a := arctan_tan (by linarith [pi_pos]) h
  refine ⟨tan_pos_of_pos_of_lt_pi_div_two ht h, arctan_le_arctan_iff.mp ?_, a⟩
  rw [a, arctan_one]
  exact ht'

theorem twoTrig (x : ℝ) :
    sin (arctan x)*cos (arctan x) = x/(1+x^2) := by
  rw [sin_arctan, cos_arctan, div_mul_div_comm, ← sq, sq_sqrt (by positivity), mul_one]

theorem threeTrig (x : ℝ) :
    sin (arctan x)^3*cos (arctan x) = x^3/(1+x^2)^2 := by
  rw [show sin (arctan x)^3*cos (arctan x) =
      sin (arctan x)^2*(sin (arctan x)*cos (arctan x)) by ring,
      sin_sq_arctan, twoTrig]
  field_simp

def two (t : ℝ) : ℝ :=
  (8*π/3)*cos t*sin t^3 - (24/π)*(t-sin t*cos t) + weight t/3

def three (t b : ℝ) : ℝ :=
  (2*π/3)*(1-b^2)*b*sin t^3*cos t -
    (12/π)*(arctan (b*tan t)-b*t) + weight t*(1-b^2)/(6*(1+b))

theorem twoPositive {t : ℝ} (ht : 0 < t) (ht' : t ≤ π/4) : 0 < two t := by
  obtain ⟨hx,hx',a⟩ := tangentParameters ht ht'
  let x := tan t
  have h : (arctan x - x/(1+x^2))/2 ≤ 1 * (x^3 * rule (x^2) (1^2*x^2)) := by
    linarith only [twoAngle (x:=x) hx.le]
  have pos := partPositive hx hx' (by norm_num) (by norm_num) (weightBound hx.le hx') h
  have eq : two (arctan x) = 4 * part x 1 (weight (arctan x)) ((arctan x-x/(1+x^2))/2) := by
    unfold two part
    rw [← twoTrig, ← threeTrig]
    ring
  rw [← a, eq]
  exact mul_pos (by norm_num) pos

theorem threePositive {t b : ℝ} (ht : 0 < t) (ht' : t ≤ π/4) (hb : 0 < b) (hb' : b < 1) :
    0 < three t b := by
  obtain ⟨hx,hx',a⟩ := tangentParameters ht ht'
  let x := tan t
  have h1 : 0 < 1-b^2 := by nlinarith
  have h : (arctan (b*x)-b*arctan x)/(1-b^2) ≤ b*(x^3*rule (x^2) (b^2*x^2)) := by
    apply (div_le_iff₀ h1).mpr
    exact (threeAngle (x:=x) hx.le hb.le hb'.le).trans_eq (by ring)
  have pos := partPositive hx hx' hb hb'.le (weightBound hx.le hx') h
  have eq : three (arctan x) b =
      (1-b^2)*part x b (weight (arctan x)) ((arctan (b*x)-b*arctan x)/(1-b^2)) := by
    unfold three part
    rw [tan_arctan, ← threeTrig]
    have hp := pi_pos
    field_simp
  rw [← a, eq]
  exact mul_pos h1 pos

end D4.Lower
