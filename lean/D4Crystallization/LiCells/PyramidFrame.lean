-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CellCentre
public import D4Crystallization.LiCells.OpenSimplex

@[expose] public section

/-! A tetrahedron with a chosen normal endpoint forms an affine frame.
Only the four sites are charged.
Paper: the doubled pyramid, `signs:double`.
-/
noncomputable section
namespace D4.Cell.Deformation
open Filter Set
open scoped Classical Topology
variable {I : Type*} [Fintype I] {v : I → E} {z : E}

def adjoin (v : I → E) (z : E) : Option I → E
  | none => z
  | some i => v i

def someEquiv (I : Type*) : I ≃ {j : Option I // j ≠ none} where
  toFun i := ⟨some i,by simp⟩
  invFun j := j.val.get (Option.ne_none_iff_isSome.mp j.property)
  left_inv i := rfl
  right_inv := by rintro ⟨_|i,hi⟩; exact False.elim (hi rfl); rfl

lemma pyramid_independent (s : Separated v) (h : legal (points v) (points v))
    (tip : z ∈ normal (points v)) : AffineIndependent ℝ (adjoin v z) := by
  refine AffineIndependent.affineIndependent_of_notMem_span (i := none) ?_ ?_
  · rw [← affineIndependent_equiv (someEquiv I)]
    exact independent_points s h
  · have sub : adjoin v z '' { j | j ≠ none } ⊆ (points v : Set E) := by
      rintro _ ⟨_|i,hi,rfl⟩
      · exact False.elim (hi rfl)
      · exact mem_points.mpr ⟨i,rfl⟩
    obtain ⟨c,r,hc⟩ := h.centre s.packed
    intro hz
    have hz' : z ∈ affineSpan ℝ (points v : Set E) := affineSpan_mono ℝ sub hz
    exact hc.normal_ne tip (hc.unique hz' tip).symm

lemma pyramid_body (hv : Function.Injective v) (z : E) :
    positive (points v) {z} = openSimplex (adjoin v z) := by
  ext x
  constructor
  · rintro ⟨w,t,u,hp,ht,hs,hu,hx⟩
    obtain rfl := mem_singleton_iff.mp hu
    let a : Option I → ℝ := fun i => Option.elim i t (fun j => w (v j))
    rw [points_sum hv] at hs
    rw [points_sum hv (fun p => w p • p)] at hx
    refine ⟨a,?_,?_,?_⟩
    · rintro (_|i)
      · exact ht
      · exact hp _ (mem_points.mpr ⟨i,rfl⟩)
    · rw [Fintype.sum_option,add_comm]
      exact hs
    · rw [Fintype.sum_option,add_comm]
      exact hx
  · rintro ⟨a,hp,hs,hx⟩
    rw [Fintype.sum_option,add_comm] at hs hx
    let w := Function.extend v (fun i => a (some i)) (fun _ => (0:ℝ))
    have ew (i : I) : w (v i) = a (some i) := hv.extend_apply _ _ _
    refine ⟨w,a none,z,?_,hp none,?_,rfl,?_⟩
    · intro p h
      obtain ⟨i,rfl⟩ := mem_points.mp h
      rw [ew]
      exact hp _
    · rw [points_sum hv]
      simpa only [ew] using hs
    · rw [points_sum hv (fun p => w p • p)]
      simpa only [ew,adjoin] using hx

end D4.Cell.Deformation
