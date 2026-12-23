-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PolyCubeSigns
public import D4Crystallization.LiCells.PolyReal

@[expose] public section

/-! The final polynomial is in Bernstein degree five in the single
variable s. The other variables range over the closed unit cube.
Paper: the final polynomial inequality, `cells:main`.
-/
noncomputable section
namespace D4.Cell.Flag
open Form
set_option maxHeartbeats 1200000

def averageG (s m t r : ℝ) :=
  avg Poly.G0 m t r + s*avg Poly.G1 m t r + s^2*avg Poly.G2 m t r +
  s^3*avg Poly.G3 m t r + s^4*avg Poly.G4 m t r

def estimate (s m t r : ℝ) :=
  avg Poly.P9 m t r - avg Poly.P9 0 0 0 + s*averageG s m t r -
  (1/1250)*(m/3+t/6+r/15)

namespace Poly
variable {s m t r : ℝ}

theorem bern5 {a b c d e f : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (p : 0 ≤ a) (q : 0 ≤ a + 1/5*b)
    (u : 0 ≤ a+2/5*b+1/10*c)
    (v : 0 ≤ a+3/5*b+3/10*c+1/10*d)
    (w : 0 ≤ a+4/5*b+3/5*c+2/5*d+1/5*e)
    (z : 0 ≤ a+b+c+d+e+f) :
    0 ≤ a + b*s + c*s^2 + d*s^3 + e*s^4 + f*s^5 := by
  have h := sub_nonneg.mpr hs'
  apply le_trans (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg p (pow_nonneg h 5))
    (mul_nonneg q (show 0 ≤ 5*s*(1-s)^4 by positivity)))
    (mul_nonneg u (show 0 ≤ 10*s^2*(1-s)^3 by positivity)))
    (mul_nonneg v (show 0 ≤ 10*s^3*(1-s)^2 by positivity)))
    (mul_nonneg w (show 0 ≤ 5*s^4*(1-s) by positivity)))
    (mul_nonneg z (pow_nonneg hs 5)))
  exact le_of_eq (by ring)

theorem main_sign (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ val m t r c0 + val m t r c1*s + val m t r c2*s^2 +
      val m t r c3*s^3 + val m t r c4*s^4 + val m t r c5*s^5 := by
  obtain ⟨p,q,u,v,w,z,_,_⟩ := all_coeffs hm hm' ht ht' hr hr'
  norm_num [d1,d2,d3,d4,d5,frac,val] at q u v w z
  exact bern5 hs hs' p q u v w z

theorem prices_pos (hm : 0 ≤ m) (hm' : m ≤ 1) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ val m t r priceA ∧ 0 ≤ val m t r priceB ∧ 0 ≤ val m t r priceC := by
  have h := sub_nonneg.mpr hm'
  have k := sub_nonneg.mpr ht'
  have l := sub_nonneg.mpr hr'
  norm_num [priceA,priceB,priceC,frac,val]
  exact ⟨by positivity,by positivity,by positivity⟩

def low (s m t r b c d : ℝ) :=
  -(2-d)*(5*d-8)/80 + (3*d-4)/120*(s+m+t) +
    val m t r L * ((2*(2-b)+b*s)*s-(2-b)*m) +
    val m t r U * ((2*(2-c)+c*m)*(s+m)-2*(2-c)*t)

theorem main_eq (s m t r : ℝ) :
    estimate s m t r - low s m t r (val m t r B) (val m t r C) (val m t r D) =
    (val m t r c0 + val m t r c1*s + val m t r c2*s^2 +
      val m t r c3*s^3 + val m t r c4*s^4 + val m t r c5*s^5) +
      s*(1-s)*val m t r priceA * (3*m-(2+m)*s) +
      val m t r priceB * (4*t-(3+t)*m) +
      val m t r priceC * (5*(1-r)-(5-r)*t) := by
  norm_num [estimate,averageG,low,c0,c1,c2,c3,c4,c5,tilt,dip,err,eps,frac,val]
  ring

end Poly
end D4.Cell.Flag
