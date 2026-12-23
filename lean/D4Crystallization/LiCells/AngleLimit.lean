-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CellAngles
public import D4Crystallization.LiCells.PackingWindow

@[expose] public section

/-!
# Small-ball limits by monotone contractions

A set need only allow contraction by strictly positive factors about the
base point. The point itself can be missing. We use a sequence of radii
strictly smaller than one to work inside each vertex's nearest region.
Paper: angle fractions and the finite volume bound, `prop:account`.
-/

noncomputable section
namespace D4.Cell
open MeasureTheory Filter Metric Set Real
open scoped Topology ENNReal

def Contracts (K : Set E) (p : E) : Prop :=
  ∀ x ∈ K, ∀ u : ℝ, 0 < u → u ≤ 1 → (1-u) • p + u • x ∈ K

def coneAt (K : Set E) (p : E) : Set E :=
  {v | ∃ r : ℝ, 0 < r ∧ p + r • v ∈ K}

def angleAt (K : Set E) (p : E) : ℝ :=
  volume.real (coneAt K p ∩ closedBall 0 1) / volume.real (closedBall (0:E) 1)

def aperture (K : Set E) (p : E) (r : ℝ) : ℝ :=
  volume.real (K ∩ closedBall p r) / volume.real (closedBall p r)

def sampleRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1 + 1)

def directions (K : Set E) (p : E) (r : ℝ) : Set E :=
  {v | p + r • v ∈ K} ∩ closedBall 0 1

variable {K : Set E} {p v : E} {r s : ℝ}

lemma sample_pos (n : ℕ) : 0 < sampleRadius n := by unfold sampleRadius; positivity

lemma sample_lt (n : ℕ) : sampleRadius n < 1 := by
  unfold sampleRadius
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

lemma sample_anti : Antitone sampleRadius := by
  intro m n h
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

lemma sample_zero : Tendsto sampleRadius atTop (𝓝 0) := by
  unfold sampleRadius
  simpa [Function.comp_def] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)

lemma directions_shrink (h : Contracts K p) (hs : 0 < s) (hr : s ≤ r) :
    directions K p r ⊆ directions K p s := by
  have hp := hs.trans_le hr
  intro v hv
  refine ⟨?_,hv.2⟩
  have e := h (p + r • v) hv.1 (s/r) (div_pos hs hp) ((div_le_one hp).mpr hr)
  rw [sub_smul,one_smul,smul_add,smul_smul,div_mul_cancel₀ _ hp.ne',
    ← add_assoc,sub_add_cancel] at e
  exact e

lemma directions_mono (h : Contracts K p) :
    Monotone (fun n => directions K p (sampleRadius n)) :=
  fun _ n le => directions_shrink h (sample_pos n) (sample_anti le)

lemma directions_exhaust (h : Contracts K p) :
    (⋃ n, directions K p (sampleRadius n)) = coneAt K p ∩ closedBall 0 1 := by
  ext v
  constructor
  · intro hv
    obtain ⟨n,hv⟩ := mem_iUnion.mp hv
    exact ⟨⟨_,sample_pos n,hv.1⟩,hv.2⟩
  · rintro ⟨⟨r,hr,hv⟩,hb⟩
    obtain ⟨n,hn⟩ := (sample_zero.eventually (gt_mem_nhds hr)).exists
    exact mem_iUnion.mpr ⟨n,directions_shrink h (sample_pos n) (le_of_lt hn) ⟨hv,hb⟩⟩

lemma aperture_rescale (K : Set E) (p : E) (hr : 0 < r) :
    aperture K p r =
      volume.real (directions K p r) / volume.real (closedBall (0:E) 1) := by
  have e : directions K p r = (r • ·) ⁻¹' ((p + ·) ⁻¹' (K ∩ closedBall p r)) := by
    ext v
    simp only [directions,mem_inter_iff,mem_preimage,mem_ofPred_eq,mem_closedBall,
      dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact and_congr_right fun _ => by simpa using (mul_le_mul_iff_right₀ hr :
      r * ‖v‖ ≤ r * 1 ↔ ‖v‖ ≤ 1).symm
  have dim : Module.finrank ℝ E = 4 := by simp [E]
  have d : volume.real (directions K p r) = (r ^ 4)⁻¹ * volume.real (K ∩ closedBall p r) := by
    rw [e, measureReal_def, Measure.addHaar_preimage_smul volume hr.ne',
      measure_preimage_add, dim, abs_of_pos (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),measureReal_def]
  rw [aperture,d, Window4.ballVolume _ hr.le, Window4.ballVolume _ zero_le_one]
  field_simp

theorem aperture_limit (h : Contracts K p) :
    Tendsto (fun n => aperture K p (sampleRadius n)) atTop (𝓝 (angleAt K p)) := by
  have t := tendsto_measure_iUnion_atTop (μ := volume) (directions_mono h)
  rw [directions_exhaust h] at t
  have f : volume (coneAt K p ∩ closedBall 0 1) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne
  simp_rw [aperture_rescale K p (sample_pos _)]
  exact ((ENNReal.tendsto_toReal f).comp t).div_const _

theorem aperture_nonneg (K : Set E) (p : E) (r : ℝ) : 0 ≤ aperture K p r :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem ball_volume_pos (p : E) (hr : 0 < r) : 0 < volume.real (closedBall p r) := by
  rw [Window4.ballVolume p hr.le]
  positivity

end D4.Cell
