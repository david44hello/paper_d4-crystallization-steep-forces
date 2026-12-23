-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ConeVolume
public import D4Crystallization.LiCells.ConeSlices

@[expose] public section

/-! Domains of the two cone charts inside the unit ball.
Paper: the vertex and edge fractions of a flag simplex, `cells:flag`. -/
noncomputable section
namespace D4.Cell.Cone
open MeasureTheory Standard Gram Real Set Metric Deformation
open scoped Classical ENNReal

def Jv : Finset Index := Finset.univ.erase (some 0)
def Je : Finset Index := Jv.erase (some 1)

lemma inV (B : Frame) (r : ℝ) (x : Tet) :
    rayMap B (fromV (r,x)) ∈ region B Jv ↔
      0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧ x.1+x.2.1+x.2.2 < r := by
  rw [show Jv = {none, some 1, some 2, some 3} from by decide +kernel]
  simp [region,ray_coord,ray_origin,fromV]
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma inE (B : Frame) (r t : ℝ) (x : Tri) :
    rayMap B (fromE ((r,x),t)) ∈ region B Je ↔
      0 < x.1 ∧ 0 < x.2 ∧ x.1+x.2 < r := by
  rw [show Je = {none, some 2, some 3} from by decide +kernel]
  simp [region,ray_coord,ray_origin,fromE]
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

lemma onV (B : Frame) {r : ℝ} (hr : 0 < r) (x : Tet) :
    rayMap B (fromV (r,r • x)) ∈ region B Jv ↔ x ∈ T₃ := by
  rw [inV]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_add,
    mul_pos_iff_of_pos_left hr,mul_lt_iff_lt_one_right hr,T₃,tetrahedron,triangle,mem_ofPred,mem_Ioo]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨a,by linarith⟩,⟨b,by linarith⟩,c,by linarith⟩
  · rintro ⟨⟨a,_⟩,⟨b,_⟩,c,d⟩
    exact ⟨a,b,c,by linarith⟩

lemma onE (B : Frame) {r : ℝ} (hr : 0 < r) (t : ℝ) (x : Tri) :
    rayMap B (fromE ((r,r • x),t)) ∈ region B Je ↔ x ∈ T₂ := by
  rw [inE]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_add,
    mul_pos_iff_of_pos_left hr,mul_lt_iff_lt_one_right hr,T₂,triangle,mem_ofPred,mem_Ioo]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,by linarith⟩,b,by linarith⟩
  · rintro ⟨⟨a,_⟩,b,c⟩
    exact ⟨a,b,by linarith⟩

lemma unit_iff (x : E) : x ∈ ball 0 1 ↔ ‖x‖^2 < 1 := by
  rw [mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,one_pow]

lemma same_index_decidable : (fun i j : Index => Classical.propDecidable (i=j)) =
    (inferInstance : DecidableEq Index) := Subsingleton.elim _ _

end D4.Cell.Cone
