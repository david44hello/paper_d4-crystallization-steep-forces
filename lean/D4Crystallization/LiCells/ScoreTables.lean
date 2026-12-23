-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ApexIdentity
public import D4Crystallization.LiCells.SimplexVolume
public import D4Crystallization.LiCells.PyramidFrame

@[expose] public section

/-!
# The four-site score as a formula in the squared distances

`score4` is an explicit expression in the six squared base distances,
with one orthant term for the apex. `data4` shows that it equals the
physical score on every legal four-site table, including contact faces.
It is used to evaluate the regular contact tetrahedron.
Paper: the cell score `eq:score`.
-/
noncomputable section
namespace D4.Cell.Gram
open SphereGram MeasureTheory Metric Deformation Real
open scoped Classical

abbrev Ix := Fin 4
def score4 (D : Ix → Ix → ℝ) : ℝ :=
  let G := SphereGram.cap D
  2 * (√G.det / 24 + angular D (border G⁻¹) some + 12 * phi (normalizeGram G⁻¹))

private lemma same_eq : (fun i j : Ix => Classical.propDecidable (i = j)) =
    (inferInstance : DecidableEq Ix) := Subsingleton.elim _ _

theorem data4 {v : Ix → E} (h : CellOK v) :
    score (squareData v) = score4 (squareData v) := by
  have n : Fintype.card Ix = 4 := Fintype.card_fin _
  obtain ⟨z,hz⟩ := four_normal_exists h.ok h.sep.packed ((points_card h.sep).trans n)
  let B := frame (show Fintype.card (Option Ix) = 5 by simp [n]) (pyramid_independent h.sep h.ok hz)
  have a := apex_normalized B
  rw [same_eq] at a
  have e : angleAt (openSimplex (adjoin v z)) z =
      phi (normalizeGram (rayGram (squareData (adjoin v z)))⁻¹) := a
  rw [four_score n h hz, simplex_volume,e,pyramid_matrix hz,same_eq]
  rfl

end D4.Cell.Gram
