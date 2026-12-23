-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerArctan

@[expose] public section

/-!
A polynomial sign certificate for the lower-level cell scores.
The 74 positive terms and the two squares are verified directly by the kernel.
Paper: the rational inequality for one to three sites, `cells:lower`.
-/
noncomputable section
namespace D4.Lower
open Real

def scaled (r s : ℝ) : ℝ :=
  let C := (r^2+5/9)*(r^2*s^2+5/9)
  let D := C*(r^2*s^2+1)
  let q := ((16/525)*D+(81/350)*(r^2*s^2+1)*r^4*s^2)*(r^2+1)^2 +
    (1/14)*(r^2+1)*C*r^4*s^2
  (1+s)*((157/50)^2*D*r^4-18*q)+(157/50)*r*s^2*D

def cert (u v : ℝ) : ℝ :=
  (415112 + 587412*v + 561600*v^2 + 7651080*v^3 + 610208*v^4 + 29154618*v^5 + 6923700*v^6) +
  u * (160045648 + 119990120*v + 9908576*v^2 + 129753744*v^3 + 283087860*v^4 + 191809710*v^5 + 43520400*v^6) +
  u^2 * (717722688 + 1279827180*v + 1177477056*v^2 + 1084418664*v^3 + 1055290740*v^4 + 576110115*v^5 + 118197450*v^6) +
  u^3 * (1825708856 + 4614605920*v + 5494286552*v^2 + 4359225088*v^3 + 2702902670*v^4 + 1070090820*v^5 + 180510750*v^6) +
  u^4 * (2983774280 + 9244533070*v + 12631467720*v^2 + 9970400730*v^3 + 4952982780*v^4 + 1408241880*v^5 + 168147000*v^6) +
  u^5 * (3324282708 + 11803913634*v + 17716537788*v^2 + 14313013332*v^3 + 6430564656*v^4 + 1406406276*v^5 + 95942700*v^6) +
  u^6 * (2583488168 + 10106661395*v + 16247350366*v^2 + 13488689254*v^3 + 5819683410*v^4 + 1078995510*v^5 + 31156650*v^6) +
  u^7 * (1393420518 + 5841439380*v + 9871632666*v^2 + 8396010504*v^3 + 3580228890*v^4 + 612283140*v^5 + 4450950*v^6) +
  u^8 * (501880176 + 2204007120*v + 3851680392*v^2 + 3336186798*v^3 + 1423960020*v^4 + 237326670*v^5) +
  u^9 * (109419660 + 492388470*v + 875357280*v^2 + 765937620*v^3 + 328258980*v^4 + 54709830*v^5) +
  u^10 * (10941966 + 49238847*v + 87535728*v^2 + 76593762*v^3 + 32825898*v^4 + 5470983*v^5)

set_option maxHeartbeats 2000000 in
theorem scaledPositive (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < scaled (1+u) (1+v) := by
  rw [show scaled (1+u) (1+v) =
      (28*(v^2-1/2)^2+8*(v-9/16)^2+15/32) + cert u v / 1417500 by
    unfold scaled cert
    ring]
  have : 0 ≤ cert u v := by
    unfold cert
    positivity
  positivity

def goal (p x b : ℝ) : ℝ :=
  b * (1+b) * (p^2 - 18*(1+x^2)^2 * rule (x^2) (b^2*x^2)) + p * x^3

set_option maxHeartbeats 2000000 in
theorem clearRule (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    scaled r s =
      ((r^2+5/9)*(r^2*s^2+5/9)*(1+r^2*s^2)*r^4*s^2) *
      goal (157/50) (1/r) (1/s) := by
  unfold scaled goal rule den
  field_simp
  ring

theorem rationalPositive {x b : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) :
    0 < goal (157/50) x b := by
  have hu : 0 ≤ 1/x-1 := sub_nonneg.mpr ((le_div_iff₀ hx).mpr (by simpa))
  have hv : 0 ≤ 1/b-1 := sub_nonneg.mpr ((le_div_iff₀ hb).mpr (by simpa))
  have good := scaledPositive (1/x-1) (1/b-1) hu hv
  rw [add_sub_cancel, add_sub_cancel,
      clearRule (1/x) (1/b) (by positivity) (by positivity), one_div_one_div,
      one_div_one_div] at good
  exact pos_of_mul_pos_right good (by positivity)

theorem piPositive {x b : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) :
    0 < goal π x b := by
  refine (rationalPositive hx hx' hb hb').trans_le ?_
  unfold goal
  have p := piBound.le
  gcongr

end D4.Lower
