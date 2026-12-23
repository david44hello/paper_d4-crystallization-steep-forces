-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.Radial

@[expose] public section

/-! Endpoint tilting in the full-support triple signs. For inward
    fraction b, the site weight is b^3. Dividing the outer endpoint
    weight by three and normalizing moves the site radially outward. -/
noncomputable section
namespace D4
namespace Tilt

def high : ℝ := 2828427124746190097603378/1000000000000000000000000
def err : ℝ := 1/1000000000000000000000000
def radius (b : ℝ) := 2 + (high-2)*(1-b)
def gap (b e t : ℝ) :=
  (radius b ^ 2 + radius e ^ 2 - 4 + 16*err - 2*t*radius b*radius e)/8

theorem bounds : high-err ≤ R ∧ R ≤ high := by
  have x : (high-err)^2 ≤ 8 := by norm_num [high,err]
  have y : 8 ≤ high^2 := by norm_num [high]
  have a : 0 < high-err := by norm_num [high,err]
  have b : 0 < high := by norm_num [high]
  constructor <;> nlinarith only [x,y,a,b,radLow,radSquare]

lemma radiusDiff {b : ℝ} (lo : 0 ≤ b) (hi : b ≤ 1) :
    rad b ≤ radius b ∧ radius b ≤ rad b + err ∧ radius b ≤ 3 := by
  have e := sub_nonneg.mpr bounds.2
  have r : high ≤ 3 := by norm_num [high]
  have d := mul_nonneg e (sub_nonneg.mpr hi)
  have u := mul_nonneg e lo
  have t := mul_nonneg (show 0 ≤ high-2 by norm_num [high]) lo
  unfold rad radius
  exact ⟨by linarith only [d],by linarith only [bounds.1,u],by linarith only [r,t]⟩

theorem gapNonneg {b e t : ℝ} (lb : 0 ≤ b) (hb : b ≤ 1)
    (le : 0 ≤ e) (he : e ≤ 1) (capT : t ≤ cap (rad b) (rad e)) (ht : t ≤ 1) :
    0 ≤ gap b e t := by
  obtain ⟨b₁,b₂,b₃⟩ := radiusDiff lb hb
  obtain ⟨e₁,e₂,e₃⟩ := radiusDiff le he
  have p : 0 ≤ rad b := by linarith only [(radRange lb hb).1]
  have q : 0 ≤ rad e := by linarith only [(radRange le he).1]
  have up : 0 ≤ err := by norm_num [err]
  have prod : 0 ≤ radius b*radius e - rad b*rad e :=
    sub_nonneg.mpr (mul_le_mul b₁ e₁ q (p.trans b₁))
  have prodTop : radius b*radius e - rad b*rad e ≤ 6*err := by
    have a := mul_le_mul (show radius b-rad b ≤ err by linarith) e₃
      (q.trans e₁) up
    have c := mul_le_mul (show radius e-rad e ≤ err by linarith) (b₁.trans b₃) p up
    linarith only [a,c]
  unfold cap at capT
  have den : 0 < 2*rad b*rad e := by
    have x := (radRange lb hb).1
    have y := (radRange le he).1
    have r : 0 < rad b := by linarith
    have s : 0 < rad e := by linarith
    positivity
  have z := (le_div_iff₀ den).mp capT
  unfold gap
  linarith only [z,mul_le_mul_of_nonneg_right ht prod,prodTop,up,
    pow_le_pow_left₀ p b₁ 2,pow_le_pow_left₀ q e₁ 2]

def scale (w : ℝ) := 3*w+(1-w)
def tilted (b : ℝ) := 3*b^3 / scale (b^3)

theorem scalePos {b : ℝ} (lo : 0 ≤ b) : 0 < scale (b^3) := by
  unfold scale
  linarith only [pow_nonneg lo 3]

theorem move {b : ℝ} (lo : 0 ≤ b) :
    0 ≤ tilted b ∧ tilted b ≤ b := by
  have p := scalePos lo
  unfold tilted
  refine ⟨div_nonneg (by positivity) p.le, (div_le_iff₀ p).mpr ?_⟩
  have z := mul_nonneg (mul_nonneg lo (sq_nonneg (1-b))) (show 0 ≤ 1+2*b by linarith)
  unfold scale
  linarith only [z]

lemma line {u b : ℝ} (x : 2 ≤ u) (lo : 0 ≤ b) (hi : b ≤ 1) :
    cap u (rad b) ≤ b*cap u 2 + (1-b)*cap u R := by
  have k := capChord x (show (0:ℝ) < 2 by norm_num)
    (show 0 < R by linarith only [radLow]) (sub_nonneg.mpr hi)
      (show 1-b ≤ 1 by linarith)
  rwa [show 1-(1-b) = b by ring,show b*2+(1-b)*R = rad b by unfold rad; ring] at k

lemma corners : cap 2 2 = 1/2 ∧ cap 2 R ≤ high/4 ∧ cap R 2 ≤ high/4 ∧ cap R R = 3/4 := by
  have r : 0 < R := by linarith only [radLow]
  have b : cap 2 R = R/4 := by unfold cap; field_simp; ring
  refine ⟨by norm_num [cap], by linarith only [bounds.2,b],?_,?_⟩
  · rw [capSymm R 2]; linarith only [bounds.2,b]
  · unfold cap; field_simp; linarith only [radSquare]

def secant (x y : ℝ) :=
  (x*y)/2 + ((1-x)*y+(1-y)*x)*(high/4) + (1-x)*(1-y)*(3/4)

theorem bilinear {x y : ℝ} (lx : 0 ≤ x) (hx : x ≤ 1) (ly : 0 ≤ y) (hy : y ≤ 1) :
    cap (rad x) (rad y) ≤ secant x y := by
  obtain ⟨a,b,c,d⟩ := corners
  have u := line (show (2:ℝ) ≤ 2 by norm_num) lx hx
  have v := line (show 2 ≤ R by linarith only [radLow]) lx hx
  rw [a] at u
  rw [d] at v
  have p : cap (rad x) 2 ≤ x*(1/2) + (1-x)*(high/4) := by
    rw [capSymm (rad x) 2]
    exact u.trans (by linarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hx)])
  have q : cap (rad x) R ≤ x*(high/4) + (1-x)*(3/4) := by
    rw [capSymm (rad x) R]
    exact v.trans (by linarith only [mul_le_mul_of_nonneg_left c lx])
  refine (line (radRange lx hx).1 ly hy).trans ?_
  unfold secant
  linarith only [mul_le_mul_of_nonneg_left p ly,mul_le_mul_of_nonneg_left q (sub_nonneg.mpr hy)]

def pay (w z t : ℝ) :=
  w*z*(1/2-t) + ((1-w)*z + (1-z)*w)*(high/4-t)/3 + (1-w)*(1-z)*(3/4-t)/9

theorem paid {b e t : ℝ} (lb : 0 ≤ b) (hb : b ≤ 1)
    (le : 0 ≤ e) (he : e ≤ 1) (sep : t ≤ cap (rad b) (rad e)) :
    0 ≤ pay (b^3) (e^3) t := by
  obtain ⟨a,c⟩ := move lb
  obtain ⟨d,f⟩ := move le
  have u := capBoth (radRange lb hb).1 (radRange le he).1 (radOrder c) (radOrder f)
    (radRange le he).2 (radRange a (c.trans hb)).2
  have v := sep.trans (u.trans (bilinear a (c.trans hb) d (f.trans he)))
  have p := scalePos lb
  have q := scalePos le
  have eq : 9 * pay (b^3) (e^3) t =
      scale (b^3)*scale (e^3)*(secant (tilted b) (tilted e) - t) := by
    unfold pay secant tilted
    field_simp
    unfold scale
    ring
  linarith only [eq,mul_nonneg (mul_pos p q).le (sub_nonneg.mpr v)]

end Tilt
end D4
