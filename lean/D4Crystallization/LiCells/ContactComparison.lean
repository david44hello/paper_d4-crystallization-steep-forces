-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ContactAverage
public import D4Crystallization.LiCells.ContactSigns

@[expose] public section

/-! The error after removing P is Lipschitz with constant 1/1250.
This includes both orders of the arguments and both endpoints.
Paper: the Lipschitz bound for the vertex integral, `cells:lipschitz`.
-/
noncomputable section
namespace D4.Cell.Flag
open Real Set

namespace Contact
theorem change_bound {q : ℝ} (h : q ∈ Icc (1/3:ℝ) 1) :
    |change q - slope Poly.P9 q| ≤ 1/1250 := by
  have pos : 0 < q := lt_of_lt_of_le (by norm_num) h.1
  have lo : 577/1000 ≤ √q :=
    le_sqrt_of_sq_le (le_trans (by norm_num : (577/1000:ℝ)^2 ≤ 1/3) h.1)
  have hi : √q ≤ 1 := by simpa only [sqrt_one] using sqrt_le_sqrt h.2
  obtain ⟨p,a,b⟩ := rate_bounds q pos h.2
  exact exact_pi lo hi (sq_sqrt pos.le) p a b

theorem error_bound {q q₀ : ℝ} (h : q ∈ Icc (1/3:ℝ) 1) (h₀ : q₀ ∈ Icc (1/3:ℝ) 1) :
    |(K 0 q - P q) - (K 0 q₀ - P q₀)| ≤ (1/1250)*|q-q₀| := by
  let f := fun x => K 0 x - P x
  let d := fun x => change x - slope Poly.P9 x
  let I := Icc (1/3:ℝ) 1
  have deriv (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt f (d x) I x :=
    ((K_deriv (lt_of_lt_of_le (by norm_num) hx.1)).sub (P_deriv x)).hasDerivWithinAt
  have bound (x : ℝ) (hx : x ∈ I) : ‖d x‖ ≤ 1/1250 := by
    rw [Real.norm_eq_abs]
    exact change_bound hx
  simpa only [f,Real.norm_eq_abs] using
    (convex_Icc (1/3:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le deriv bound h₀ h
end Contact

theorem contact_comparison : ContactComparison := by
  intro q q₀ l u l₀ u₀
  have a := Contact.error_bound (q:=q) (q₀:=q₀) ⟨l,u⟩ ⟨l₀,u₀⟩
  linarith only [(abs_le.mp a).1]

end D4.Cell.Flag
