-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Simplex
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Labels and strict sectors of a finite packing in real dimension four

The normal endpoint has weight zero at a stalled face. All labelled sites
have strictly positive weight. Thus the sector includes the relative interior
of its labelled simplex even when no normal endpoint is visible.
Paper: labels and sectors, `sec:partition`.
-/

noncomputable section
namespace D4.Cell

abbrev E := EuclideanSpace ℝ (Fin 4)

def legal (X S : Finset E) : Prop :=
  S ⊆ X ∧ S.Nonempty ∧ ∃ (x : E) (r : ℝ), r < Real.sqrt 2 ∧ ∀ p ∈ S, dist x p = r

def normal (S : Finset E) : Set E := {z | ∀ s ∈ S, dist z s = Real.sqrt 2}

def visible (X S : Finset E) : Set E :=
  {z | z ∈ normal S ∧ ∀ p ∈ X, Real.sqrt 2 ≤ dist z p}

def mixed (S : Finset E) (Y : Set E) : Set E :=
  {x | ∃ (w : E → ℝ) (t : ℝ) (z : E), (∀ s ∈ S, 0 < w s) ∧ 0 ≤ t ∧
       ((∑ s ∈ S, w s) + t = 1) ∧ (0 < t → z ∈ Y) ∧
       x = (∑ s ∈ S, w s • s) + t • z}

def full (S : Finset E) : Set E := mixed S (normal S)
def sector (X S : Finset E) : Set E := mixed S (visible X S)

variable {X S T : Finset E}

lemma legal.face (hS : legal X S) (hT : T ⊆ S) (hne : T.Nonempty) : legal X T := by
  obtain ⟨hX, _, z, r, hr, hd⟩ := hS
  exact ⟨hT.trans hX, hne, z, r, hr, fun p hp => hd p (hT hp)⟩

lemma mixed_mono {Y Z : Set E} (h : Y ⊆ Z) : mixed S Y ⊆ mixed S Z := by
  rintro x ⟨w,t,z,hp,ht,hs,hz,hx⟩
  exact ⟨w,t,z,hp,ht,hs,fun h' => h (hz h'),hx⟩

lemma sector_subset_full (X S : Finset E) : sector X S ⊆ full S :=
  mixed_mono fun _ h => h.1

end D4.Cell
