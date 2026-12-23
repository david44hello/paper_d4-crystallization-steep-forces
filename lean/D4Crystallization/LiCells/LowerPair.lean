-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerCone

@[expose] public section

/-! Physical two-site sign, including the complete tangent aperture at the midpoint.
Paper: one and two sites, `cells:pair` and `signs:low`. -/
noncomputable section
namespace D4.Cell
open MeasureTheory Metric Real Set Lower
open scoped Classical

namespace EdgeFrame
variable {p q : E} {h : ℝ} (f : EdgeFrame p q h)

theorem tipSub :
    tangent {p,q} p ∩ closedBall 0 1 ⊆ f.a.chart ⁻¹' tipRegion h := by
  rintro v ⟨⟨r,hr,w,t,z,hw,ht,hs,hz,hx⟩,hv⟩
  simp only [Finset.sum_insert (show p ∉ ({q} : Finset E) by simpa using f.ne),
    Finset.sum_singleton] at hs hx
  have hh := f.pos
  have hp := f.hp
  have hw' := hw q (by simp)
  have d : r • v = w q • (q-p) + t • (z-p) := by
    rw [show w p = 1-w q-t by linarith] at hx
    rw [show r • v = (p+r • v)-p by abel, hx]
    module
  have a := congrArg f.a.axial d
  have b := congrArg (fun v => ‖f.a.across v‖) d
  rw [f.a.axial_smul, f.a.axial_add, f.a.axial_smul, f.a.axial_smul, f.ax] at a
  rw [f.a.across_smul, f.a.across_add, f.a.across_smul, f.a.across_smul, f.tr, smul_zero,
    zero_add,norm_smul,norm_smul,Real.norm_of_nonneg hr.le,Real.norm_of_nonneg ht] at b
  have ab : r*f.a.axial v = w q * (2*h) + t*h ∧ r*‖f.a.across v‖ = t * height h := by
    rcases ht.eq_or_lt with e|e
    · rw [← e] at a b ⊢
      simpa using And.intro a b
    · obtain ⟨l,k⟩ := f.normalData (hz e)
      rw [l] at a
      rw [k] at b
      exact ⟨a,b⟩
  have sa : 0 < f.a.axial v := pos_of_mul_pos_right (ab.1.symm ▸
    add_pos_of_pos_of_nonneg (mul_pos hw' (mul_pos two_pos hh)) (mul_nonneg ht hh.le)) hr.le
  have sq : f.a.axial v ^ 2 + ‖f.a.across v‖^2 ≤ 1 := by
    rw [← f.a.normEq]
    rw [mem_closedBall, dist_zero_right] at hv
    nlinarith [norm_nonneg v]
  change f.a.axial v ∈ Icc 0 1 ∧ ‖f.a.across v‖ ≤ Lower.cap (height h / h) (f.a.axial v)
  refine ⟨⟨sa.le,by nlinarith [sq_nonneg ‖f.a.across v‖]⟩,le_min ?_ ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hh]
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [← mul_assoc,ab.2,mul_left_comm r,ab.1]
    nlinarith only [mul_pos (mul_pos hp hw') hh]
  · exact le_sqrt_of_sq_le (by linarith)

include f
theorem tipBound : angle {p,q} p ≤ coneVertex h / (π^2/2) := by
  have m := tipMeasurable h
  have l : volume (f.a.chart ⁻¹' tipRegion h) ≠ ⊤ := by
    rw [f.a.chartPreserving.measure_preimage m.nullMeasurableSet]
    exact tipFinite h
  have b := measureReal_mono f.tipSub l
  rw [transfer f.a.chartPreserving m,tipMeasure f.pos] at b
  rw [angle,unitMeasure]
  exact div_le_div_of_nonneg_right b (by positivity)

theorem sole : Physical.edges {p,q} = {{p,q}} := by
  ext e
  rw [Finset.mem_singleton]
  constructor
  · intro k
    obtain ⟨s,c,_⟩ := Physical.mem_edges.mp k
    apply Finset.eq_of_subset_of_card_le s
    rw [c]
    exact (Finset.card_eq_two.mpr ⟨p,q,f.ne,rfl⟩).le
  · rintro rfl
    exact Physical.pair_edge (by simp) (by simp) f.ne f.short

theorem positive (finit : volume (full {p,q}) ≠ ⊤) : 0 < fullScore {p,q} := by
  obtain ⟨g⟩ := make f.lo f.hi ((dist_comm q p).trans f.sep)
  have b := g.tipBound
  rw [Finset.pair_comm] at b
  have vol := f.volumeBound g finit
  have zero := doubleConePositive f.lo f.hi
  rw [← coneIdentity f.lo f.hi] at zero
  rw [fullScore,f.sole,Finset.sum_singleton,Finset.sum_insert
    (show p ∉ ({q} : Finset E) by simpa using f.ne),Finset.sum_singleton,f.middle,f.pay]
  linarith only [f.tipBound,b,vol,zero]

end EdgeFrame

theorem twoSitePositive {p q : E} (ne : p ≠ q)
    (hp : (({p,q} : Finset E) : Set E).Pairwise (fun p q => 2 ≤ dist p q))
    (hl : legal {p,q} {p,q}) : 0 < fullScore {p,q} := by
  have d := hp (show p ∈ ({p,q} : Finset E) by simp) (show q ∈ ({p,q} : Finset E) by simp) ne
  obtain ⟨x,r,u,v⟩ := hl.2.2
  have hi : dist p q/2 < √2 := by
    linarith [v p (by simp),v q (by simp),dist_comm p x,dist_triangle p x q]
  obtain ⟨f⟩ := EdgeFrame.make (by linarith) hi (show dist p q = 2*(dist p q/2) by ring)
  exact f.positive (full_finite hl hp)

end D4.Cell
