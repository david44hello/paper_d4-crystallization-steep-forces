-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ApexIdentity

@[expose] public section

/-! Exact ray and dual Grams at the four-site all-contact face.
The apex is indexed by none. All edge lengths in D are squared.
Paper: the regular contact case, `cells:contact`.
-/
noncomputable section
namespace D4.Cell.Contact
open Real SphereGram Gram
open scoped Classical

abbrev I := Fin 4
abbrev J := Option I
abbrev Id4 := (1 : Matrix I I ℝ)
def D := fourLayout.matrix (fun _ => 4)
def B := border ((SphereGram.cap D)⁻¹)

theorem cap_eq : SphereGram.cap D = (2 : ℝ) • Id4 := by
  ext i j
  by_cases h : i = j <;> norm_num [D,Layout.matrix,SphereGram.cap,Id4,Matrix.one_apply,h]

theorem fits : Fits D := by
  refine ⟨fun i => if_pos rfl, fun i j n => ?_,?_⟩
  · simp [D,Layout.matrix,n]
  rw [cap_eq]
  exact Matrix.PosDef.one.smul (by norm_num : (0:ℝ) < 2)

theorem determinant : (SphereGram.cap D).det = 16 := by
  rw [cap_eq,Matrix.det_smul,Matrix.det_one]
  norm_num [I]

theorem inverse : (SphereGram.cap D)⁻¹ = (1/2 : ℝ) • Id4 := by
  rw [cap_eq]
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  norm_num [Id4]

theorem sqrt4 : √4 = 2 := by
  rw [show (4 : ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

theorem normalized : normalizeGram (SphereGram.cap D)⁻¹ = Id4 := by
  rw [inverse]
  ext i j
  by_cases h : i = j <;> norm_num [normalizeGram,Id4,Matrix.one_apply,h,Real.sqrt_div,sqrt4]

theorem apex : phi (normalizeGram (SphereGram.cap D)⁻¹) = 1/16 := by
  rw [normalized,phi_identity]

theorem nn : B none none = 2 := by
  norm_num [B,inverse,border,Id4,Matrix.one_apply,I]

theorem ns (i : I) : B none (some i) = -(1/2) := by
  simp [B,inverse,border,Id4,Matrix.one_apply]

theorem sn (i : I) : B (some i) none = -(1/2) := by
  simp [B,inverse,border,Id4,Matrix.one_apply]

theorem ss (i j : I) : B (some i) (some j) = if i = j then 1/2 else 0 := by
  by_cases h : i = j <;> simp [B,inverse,border,Id4,h]

theorem arc : arccos (1/2) = π/3 := by
  rw [← cos_pi_div_three,arccos_cos (by positivity) (by linarith [pi_pos])]

theorem ns_angle (i : I) : angleOf B none (some i) = π/3 := by
  rw [angleOf,ns,nn,ss]
  norm_num [arc]

theorem sn_angle (i : I) : angleOf B (some i) none = π/3 := by
  rw [angleOf,sn,nn,ss]
  norm_num [arc]

theorem ss_angle {i j : I} (ne : i ≠ j) : angleOf B (some i) (some j) = π/2 := by
  simp [angleOf,ss,ne]

end D4.Cell.Contact
