-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerFrame

@[expose] public section

/-! Strict double-cone interior and its two disjoint halves.
Paper: one and two sites, `cells:pair` and `signs:low`. -/
noncomputable section
namespace D4.Cell
open MeasureTheory Metric Real Set Lower Filter
open scoped Classical Topology

theorem transfer {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    {f : α → β} (hf : MeasurePreserving f) {A : Set β} (hA : MeasurableSet A) :
    volume.real (f ⁻¹' A) = volume.real A := by
  rw [measureReal_def, measureReal_def, hf.measure_preimage hA.nullMeasurableSet]

theorem unitMeasure : volume.real (closedBall (0:E) 1) = π^2/2 := by
  rw [Window4.ballVolume 0 zero_le_one,one_pow,mul_one]

namespace EdgeFrame
variable {p q : E} {h : ℝ} (f : EdgeFrame p q h)

theorem inside (x : E)
    (l : ‖f.a.across (x-p)‖*h < height h * f.a.axial (x-p))
    (r : ‖f.a.across (x-p)‖*h < height h * (2*h-f.a.axial (x-p))) :
    x ∈ full {p,q} := by
  let s := f.a.axial (x-p)
  let z := f.a.across (x-p)
  let t := ‖z‖ / height h
  let b := (s/h - t)/2
  have hh := f.pos
  have hp := f.hp
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) hp.le
  have bl : t < s/h := (div_lt_div_iff₀ hp hh).mpr (by rw [mul_comm s]; exact l)
  have br : t < (2*h-s)/h := (div_lt_div_iff₀ hp hh).mpr (by rw [mul_comm (2*h-s)]; exact r)
  rw [sub_div, mul_div_cancel_right₀ _ hh.ne'] at br
  have hb : 0 < b := by dsimp [b]; linarith
  have ha : 0 < 1-t-b := by dsimp [b]; linarith
  obtain ⟨v,hv,kv⟩ := f.a.coordinates h (t⁻¹ • z)
  refine ⟨fun w => if w=p then 1-t-b else b,t,v+p,?_,ht,?_,?_,?_⟩
  · intro w _
    dsimp only
    split <;> assumption
  · simp [f.ne, f.ne.symm]
  · intro tp
    apply f.makeNormal
    · rwa [add_sub_cancel_right]
    rw [add_sub_cancel_right, kv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht),
      inv_mul_eq_div, div_eq_iff tp.ne', mul_comm]
    exact (div_mul_cancel₀ _ hp.ne').symm
  · have e : x-p = b • (q-p) + t • v := by
      apply f.a.congr
      · rw [f.a.axial_add, f.a.axial_smul, f.a.axial_smul, f.ax, hv]
        change s = b * (2*h) + t*h
        unfold b
        field_simp
        ring
      · rw [f.a.across_add, f.a.across_smul, f.a.across_smul, f.tr, kv, smul_zero, zero_add]
        change z = t • t⁻¹ • z
        rcases ht.eq_or_lt with h0|h0
        · have hz : z=0 := norm_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right hp.ne')
          simp [hz]
        · exact (smul_inv_smul₀ h0.ne' z).symm
    simp [f.ne, f.ne.symm]
    rw [show x = (x-p)+p by abel, e]
    module

def half := f.a.atPoint p ⁻¹' halfRegion h

theorem halfData {x : E} (hx : x ∈ f.half) :
    x ∈ full {p,q} ∧ dist x p < dist x q := by
  change f.a.axial (x-p) ∈ Ioo 0 h ∧
    ‖f.a.across (x-p)‖ < height h * f.a.axial (x-p) / h at hx
  have hl := (lt_div_iff₀ f.pos).mp hx.2
  refine ⟨f.inside x hl (hl.trans (mul_lt_mul_of_pos_left (by linarith [hx.1.2]) f.hp)), ?_⟩
  apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
  rw [f.first, f.second]
  nlinarith only [mul_pos f.pos (sub_pos.mpr hx.1.2)]

theorem halfVol : volume.real f.half = coneVolume h / 2 :=
  (transfer (f.a.atPreserving p) (halfMeasurable h)).trans (halfMeasure f.pos)

include f
theorem volumeBound (g : EdgeFrame q p h) (finit : volume (full {p,q}) ≠ ⊤) :
    coneVolume h ≤ volume.real (full {p,q}) := by
  have u : f.half ⊆ full {p,q} := fun _ k => (f.halfData k).1
  have v : g.half ⊆ full {p,q} := by
    rw [Finset.pair_comm]
    exact fun _ k => (g.halfData k).1
  have d : Disjoint f.half g.half := Set.disjoint_left.mpr fun _ hu hv =>
    (f.halfData hu).2.not_ge (g.halfData hv).2.le
  have m : MeasurableSet g.half := (g.a.atPreserving q).measurable (halfMeasurable h)
  have b := measureReal_mono (union_subset u v) finit
  rw [measureReal_union d m (measure_ne_top_of_subset u finit) (measure_ne_top_of_subset v finit),
    f.halfVol,g.halfVol] at b
  linarith

theorem middle : angle {p,q} (mid {p,q}) = 1 := by
  have e : tangent {p,q} (mid {p,q}) = univ := by
    apply eq_univ_of_forall
    intro v
    let m := mid {p,q}
    let F : ℝ → E := fun t => m+t • v-p
    have hf : Continuous F := by dsimp [F]; fun_prop
    have a := f.a.axialCont.comp hf
    have b := (f.a.acrossCont.comp hf).norm
    have h0 : F 0 = m-p := by simp [F]
    have c : 0 < height h * h := mul_pos f.hp f.pos
    have q1 : ∀ᶠ t in 𝓝 (0:ℝ), ‖f.a.across (F t)‖ * h < height h * f.a.axial (F t) :=
      (b.mul continuous_const).continuousAt.eventually_lt (continuous_const.mul a).continuousAt
        (by simp [Function.comp,h0,m,f.midCoord.1,f.midCoord.2,c])
    have q2 : ∀ᶠ t in 𝓝 (0:ℝ), ‖f.a.across (F t)‖ * h < height h * (2*h-f.a.axial (F t)) :=
      (b.mul continuous_const).continuousAt.eventually_lt
        (continuous_const.mul (continuous_const.sub a)).continuousAt
        (by simp [Function.comp,h0,m,f.midCoord.1,f.midCoord.2,show 2*h-h=h by ring,c])
    have tp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,ht1,ht2⟩ := (tp.and ((q1.and q2).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨t,ht,f.inside _ ht1 ht2⟩
  rw [angle,e,univ_inter,unitMeasure,div_self (by positivity)]

end EdgeFrame
end D4.Cell
