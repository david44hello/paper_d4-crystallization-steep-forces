-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerCells

@[expose] public section

/-!
The lower-level Marchal signs in the physical radius and half-edge variables.
Each formula uses volume minus twelve times the vertex fractions plus
one third the cubic credit times the edge fraction.
Paper: the rational inequality for one to three sites, `cells:lower`.
-/
noncomputable section
namespace D4.Lower
open Real

def credit (h : ℝ) : ℝ := ((2*√2 - 2*h)/(2*√2 - 2))^3
def alpha (h : ℝ) : ℝ := arccos (h/√2)
def height (h : ℝ) : ℝ := √(2-h^2)
def doubleCone (h : ℝ) : ℝ :=
  (2*π/3)*h*(height h)^3 -
    (24/π)*(alpha h - h * height h / 2) + credit h/3
def wedge (h r : ℝ) : ℝ :=
  let q := √(r^2-h^2)
  let b := q / height h
  h*q*π*(2-r^2)/6 - (12/π)*(arctan (q/h) - b*alpha h) +
    credit h * (1-b) / 6

theorem singlePositive : 0 < 2*π^2 - 12 := by
  nlinarith only [piBound]

theorem edgeAngle {h : ℝ} (hh : 1 ≤ h) (h' : h < √2) :
    0 < alpha h ∧ alpha h ≤ π/4 ∧
    √2*cos (alpha h) = h ∧ √2*sin (alpha h) = height h := by
  have hq := (show 0 < √(2:ℝ) by positivity)
  have h2 : (√2)^2 = (2:ℝ) := sq_sqrt (by norm_num)
  have h₁ : h/√2 < 1 := (div_lt_one hq).mpr h'
  have h₂ : √2 / 2 ≤ h / √2 := (le_div_iff₀ hq).mpr (by nlinarith)
  have h₃ : -1 ≤ h/√2 := by linarith
  unfold alpha
  refine ⟨arccos_pos.mpr h₁, arccos_le_pi_div_four.mpr h₂, ?_, ?_⟩
  · rw [cos_arccos h₃ h₁.le]
    field_simp
  · rw [sin_arccos, ← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    unfold height
    congr 1
    rw [div_pow, h2]
    ring

theorem actualCredit {h : ℝ} (hh : 1 ≤ h) (h' : h < √2) :
    weight (alpha h) = credit h := by
  have eq := (edgeAngle hh h').2.2.1
  unfold weight credit
  rw [mul_assoc 2 (√2) _, eq]

theorem doubleConePositive {h : ℝ} (hh : 1 ≤ h) (h' : h < √2) :
    0 < doubleCone h := by
  obtain ⟨ht, ht', hc, hs⟩ := edgeAngle hh h'
  suffices e : doubleCone h = two (alpha h) by
    exact e.symm ▸ twoPositive ht ht'
  unfold doubleCone two
  rw [actualCredit hh h', ← hs]
  conv_lhs => lhs; lhs; lhs; rhs; rw [← hc]
  conv_lhs => lhs; rhs; rhs; rhs; lhs; lhs; rw [← hc]
  have h2 : (√2)^2 = (2:ℝ) := sq_sqrt (by norm_num)
  ring_nf
  simp only [show (√2)^4 = (4:ℝ) by rw [show (4:ℕ) = 2*2 by rfl, pow_mul, h2]; norm_num, h2]
  ring

theorem wedgePositive {h r : ℝ} (hh : 1 ≤ h) (hr : h < r) (hr' : r < √2) :
    0 < wedge h r := by
  have h' := hr.trans hr'
  obtain ⟨ht, ht', hc, hs⟩ := edgeAngle hh h'
  have h2 : (√2)^2 = (2:ℝ) := sq_sqrt (by norm_num)
  have h0 : 0 < h := by linarith
  have q0 : 0 < r^2-h^2 := by nlinarith
  have q1 : r^2-h^2 < 2-h^2 := by nlinarith [sqrt_nonneg 2]
  have hsq : 0 < 2-h^2 := q0.trans q1
  have hh2 : (height h)^2 = 2-h^2 := sq_sqrt hsq.le
  have hh0 : 0 < height h := sqrt_pos.mpr hsq
  let q := √(r^2-h^2)
  let b := q / height h
  have qsq : q^2 = r^2-h^2 := sq_sqrt q0.le
  have qp : 0 < q := sqrt_pos.mpr q0
  have bp : 0 < b := div_pos qp hh0
  have bl : b < 1 := (div_lt_one hh0).mpr (by nlinarith)
  have bq : b * height h = q := div_mul_cancel₀ q hh0.ne'
  have ub : (1-b^2)*(height h)^2 = 2-r^2 := by
    nlinarith only [hh2, qsq, congrArg (fun v : ℝ => v^2) bq]
  have tan : b*tan (alpha h) = q/h := by
    rw [tan_eq_sin_div_cos]
    have c0 : 0 < cos (alpha h) := pos_of_mul_pos_right (hc.symm ▸ h0) (by positivity)
    field_simp
    rw [← hs] at bq
    linear_combination cos (alpha h) * bq - b * sin (alpha h) * hc
  have vol : (2*π/3)*(1-b^2)*b*sin (alpha h)^3*cos (alpha h) =
      h*q*π*(2-r^2)/6 := by
    rw [← ub, ← bq, ← hs]
    conv_rhs => lhs; lhs; lhs; lhs; rw [← hc]
    ring_nf
    rw [show (√2)^4 = (4:ℝ) by rw [show (4:ℕ) = 2*2 by rfl, pow_mul, h2]; norm_num]
    ring
  have edge : weight (alpha h)*(1-b^2)/(6*(1+b)) = credit h*(1-b)/6 := by
    rw [actualCredit hh h']
    field_simp
    ring
  have ok := threePositive ht ht' bp bl
  unfold three at ok
  rw [tan, vol, edge] at ok
  exact ok

end D4.Lower
