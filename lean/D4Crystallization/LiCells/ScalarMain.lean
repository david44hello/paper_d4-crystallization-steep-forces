-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ScalarMainSign
public import D4Crystallization.LiCells.FlagScalar

@[expose] public section

/-! The geometric radius constraints imply the three slacks. The prices
can be extended by their positive parts outside the admissible box.
Paper: the final polynomial inequality, `cells:main`.
-/
noncomputable section
namespace D4.Cell.Flag
open Form
set_option maxHeartbeats 1200000

def M (b : ℝ) := 3*b/2-2
def X (c : ℝ) := 2*c-3
def R (d : ℝ) := 5*(2-d)/2

def lambda (b c d : ℝ) := max 0 (val (M b) (X c) (R d) Poly.L)
def mu (c d : ℝ) := max 0 (val 0 (X c) (R d) Poly.U)

theorem main_bound {a b c d : ℝ} (h : Fits a b c d) :
    target a b c d + lambda b c d * first a b + mu c d * second a b c ≤
      estimate (a-1) (M b) (X c) (R d) := by
  have s := sub_nonneg.mpr h.alo
  have s' : a-1 ≤ 1 := by linarith [h.ab,h.bc,h.cd,h.dhi]
  have m : 0 ≤ M b := by unfold M; linarith [h.blo]
  have m' : M b ≤ 1 := by unfold M; linarith [h.bc,h.cd,h.dhi]
  have t : 0 ≤ X c := by unfold X; linarith [h.clo]
  have t' : X c ≤ 1 := by unfold X; linarith [h.cd,h.dhi]
  have r : 0 ≤ R d := by unfold R; linarith [h.dhi]
  have r' : R d ≤ 1 := by unfold R; linarith [h.dlo]
  have ga : 0 ≤ 3*M b-(2+M b)*(a-1) := by
    unfold M
    linarith only [h.gapA]
  have gb : 0 ≤ 4*X c-(3+X c)*M b := by
    unfold M X
    linarith only [h.gapB]
  have gc : 0 ≤ 5*(1-R d)-(5-R d)*X c := by
    unfold X R
    linarith only [h.gapC]
  obtain ⟨l,u⟩ := (Poly.all_coeffs m m' t t' r r').2.2.2.2.2.2
  obtain ⟨ha,hb,hc⟩ := Poly.prices_pos m m' t t' r r'
  have p := Poly.main_sign s s' m m' t t' r r'
  have e := Poly.main_eq (a-1) (M b) (X c) (R d)
  have eqB : val (M b) (X c) (R d) Poly.B = b := by
    norm_num [Poly.B,Poly.baseB,frac,val,M]
    ring
  have eqC : val (M b) (X c) (R d) Poly.C = c := by
    norm_num [Poly.C,Poly.baseC,frac,val,X]
    ring
  have eqD : val (M b) (X c) (R d) Poly.D = d := by
    norm_num [Poly.D,Poly.baseD,frac,val,R]
    ring
  rw [eqB,eqC,eqD] at e
  have eqU : val 0 (X c) (R d) Poly.U = val (M b) (X c) (R d) Poly.U := rfl
  rw [lambda,mu,eqU,max_eq_right l,max_eq_right u]
  have non := add_nonneg (add_nonneg (add_nonneg p
    (mul_nonneg (mul_nonneg (mul_nonneg s (sub_nonneg.mpr s')) ha) ga))
    (mul_nonneg hb gb)) (mul_nonneg hc gc)
  rw [← e] at non
  refine le_trans ?_ (sub_nonneg.mp non)
  exact le_of_eq (by unfold Poly.low target first second M X; ring)

end D4.Cell.Flag
