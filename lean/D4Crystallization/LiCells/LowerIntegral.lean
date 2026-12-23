-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerSlice

@[expose] public section

/-!
The elementary cross-section integrals give exactly the cubic cell scores.
These real integrals remain separate from their geometric identification.
Paper: the ball sections of the lower cells, `cells:sections` (`cells:cap`, `cells:disc`).
-/
noncomputable section
namespace D4.Lower
open Real intervalIntegral Set

def coneVolume (h : ℝ) :=
  2 * (∫ s in (0:ℝ)..h, (4*π/3)*(height h*s/h)^3)

def coneVertex (h : ℝ) :=
  ∫ s in (0:ℝ)..1, (4*π/3)*(cap (height h/h) s)^3

def wedgeVolume (h q r : ℝ) :=
  ∫ p in (0:ℝ)..q, 2*h*(1-p/q)*(π*((p/q)^2*(2-r^2)))

def wedgeVertex (b k : ℝ) :=
  ∫ s in (0:ℝ)..1, ∫ p in (0:ℝ)..cap k s, diskArea b s p

def wedgeMiddle (b : ℝ) :=
  2*(∫ s in (0:ℝ)..1, ∫ p in (0:ℝ)..rib s, diskArea b s p)

theorem coneVol {h : ℝ} (hh : 0 < h) :
    coneVolume h = (2*π/3)*h*(height h)^3 := by
  unfold coneVolume
  have e : (∫ s in (0:ℝ)..h, (4*π/3)*(height h*s/h)^3) =
      ∫ s in (0:ℝ)..h, 0*s+((4*π/3)*(height h/h)^3)*s^3 := by
    apply integral_congr
    intro s _
    dsimp only
    field_simp
    ring
  rw [e, cubicIntegral]
  field_simp
  ring

theorem coneVertexVol {h : ℝ} (hh : 1 ≤ h) (h' : h < √2) :
    coneVertex h = (π/2)*(alpha h - h * height h / 2) := by
  obtain ⟨hα, ht, hc, hs⟩ := edgeAngle hh h'
  have h0 : 0 < h := by linarith
  have ht0 : 0 ≤ height h := sqrt_nonneg _
  have w : 0 < cos (alpha h) := by
    exact pos_of_mul_pos_right (hc.symm ▸ h0) (by positivity)
  have t : tan (alpha h) = height h / h := by
    rw [tan_eq_sin_div_cos]
    apply (div_eq_div_iff w.ne' h0.ne').mpr
    linear_combination cos (alpha h)*hs - sin (alpha h)*hc
  have a := (tangentParameters hα ht).2.2
  have h2 : (√2)^2 = (2:ℝ) := sq_sqrt (by norm_num)
  unfold coneVertex
  rw [integral_const_mul, coneIntegral (div_nonneg ht0 h0.le), ← t, ← twoTrig, a]
  calc
    _ = (π/2)*(alpha h - (√2*cos (alpha h))*(√2*sin (alpha h))/2) := by
      linear_combination (π*cos (alpha h)*sin (alpha h)/4)*h2
    _ = _ := by rw [hc,hs]

theorem wedgeVol {q : ℝ} (hq : 0 < q) (h r : ℝ) :
    wedgeVolume h q r = h*q*π*(2-r^2)/6 := by
  let c := 2*h*π*(2-r^2)/q^2
  have d : ∀ p : ℝ, HasDerivAt (fun s => c*(s^3/3-s^4/(4*q)))
      (2*h*(1-p/q)*(π*((p/q)^2*(2-r^2)))) p := by
    intro p
    convert (((((hasDerivAt_id' p).pow 3).div_const 3).sub
      (((hasDerivAt_id' p).pow 4).div_const (4*q))).const_mul c) using 1 <;> try rfl
    dsimp [c]
    field_simp
  unfold wedgeVolume
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => d s) ((by fun_prop :
    Continuous (fun p => 2*h*(1-p/q)*(π*((p/q)^2*(2-r^2))))).intervalIntegrable _ _)]
  dsimp [c]
  field_simp
  ring

theorem coneIdentity {h : ℝ} (hh : 1 ≤ h) (h' : h < √2) :
    coneVolume h - 12 * (2 * (coneVertex h / (π^2/2))) + credit h/3 =
      doubleCone h := by
  rw [coneVol (by linarith : 0 < h), coneVertexVol hh h']
  unfold doubleCone
  have p := pi_pos
  field_simp
  ring

theorem wedgeIdentity {h r : ℝ} (hh : 1 ≤ h) (hr : h < r) (hr' : r < √2) :
    let q := √(r^2-h^2)
    let b := q / height h
    wedgeVolume h q r - 12 * (2 * (wedgeVertex b (q/h) / (π^2/2))) +
      credit h * (wedgeMiddle b / (π^2/2)) / 3 = wedge h r := by
  let q := √(r^2-h^2)
  let b := q / height h
  have h0 : 0 < h := by linarith
  have h2 : (√2)^2 = (2:ℝ) := sq_sqrt (by norm_num)
  have q0 : 0 < r^2-h^2 := by nlinarith
  have q1 : r^2-h^2 < 2-h^2 := by nlinarith
  have hp : 0 < height h := sqrt_pos.mpr (q0.trans q1)
  have qp : 0 < q := sqrt_pos.mpr q0
  have bp : 0 < b := div_pos qp hp
  have bl : b ≤ 1 := (div_le_one hp).mpr (sqrt_le_sqrt q1.le)
  have hk := (div_pos qp h0).le
  obtain ⟨hα, ht, hc, hs⟩ := edgeAngle hh (hr.trans hr')
  have w : 0 < cos (alpha h) := pos_of_mul_pos_right (hc.symm ▸ h0) (by positivity)
  have t : tan (alpha h) = q / h / b := by
    have bb : q / h / b = height h / h := by
      unfold b
      field_simp
    rw [bb, tan_eq_sin_div_cos]
    apply (div_eq_div_iff w.ne' h0.ne').mpr
    linear_combination cos (alpha h)*hs - sin (alpha h)*hc
  have a := (tangentParameters hα ht).2.2
  change wedgeVolume h q r - 12 * (2 * (wedgeVertex b (q/h) / (π^2/2))) +
      credit h * (wedgeMiddle b / (π^2/2)) / 3 = _
  unfold wedgeVertex wedgeMiddle
  rw [wedgeVol qp, wedgeCap bp bl hk, wedgeLink bp bl, ← t, a]
  change _ = h*q*π*(2-r^2)/6 - (12/π)*(arctan (q/h) - b*alpha h) + credit h * (1-b) / 6
  have p := pi_pos
  field_simp
  ring

end D4.Lower
