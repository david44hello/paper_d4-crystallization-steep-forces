-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PivotSums
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-!
# Nonnegative multipliers on triple and quartet domains

Order the edges of a quartet as 12,13,14,23,24,34. The six edge
slacks and the four principal order-three minors use elementary
symmetric polynomials in the verifier. The determinant formula accounts
for the three pairs of opposite edges and the six oriented 4-cycles.
-/

noncomputable section
namespace D4.Physical
open Finset
open scoped RealInnerProductSpace

def det₃ (x y z : ℝ) : ℝ := 1 - x*x - y*y - z*z + 2*x*y*z

def det₄ (x y z u v w : ℝ) : ℝ :=
  let p := x*w
  let q := y*v
  let r := z*u
  1 - x*x - y*y - z*z - u*u - v*v - w*w +
    2*x*y*u + 2*x*z*v + 2*y*z*w + 2*u*v*w +
    p*p + q*q + r*r - 2*(p*q + p*r + q*r)

theorem determinant (x y z u v w : ℝ) :
    Matrix.det !![1,x,y,z; x,1,u,v; y,u,1,w; z,v,w,1] = det₄ x y z u v w := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  change (-1:ℝ)^0 * 1 * (1*1*1 - 1*w*w - u*u*1 + u*w*v + v*u*w - v*1*v) +
    (-1:ℝ)^1 * x * (x*1*1 - x*w*w - u*y*1 + u*w*z + v*y*w - v*1*z) +
    (-1:ℝ)^2 * y * (x*u*1 - x*w*v - 1*y*1 + 1*w*z + v*y*v - v*u*z) +
    (-1:ℝ)^3 * z * (x*u*w - x*1*v - 1*y*w + 1*1*z + u*y*v - u*u*z) = _
  unfold det₄
  ring

theorem fourGram {a b c d : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    0 ≤ det₄ ⟪a,b⟫ ⟪a,c⟫ ⟪a,d⟫ ⟪b,c⟫ ⟪b,d⟫ ⟪c,d⟫ := by
  have m : Matrix.gram ℝ ![a,b,c,d] =
      !![1,⟪a,b⟫,⟪a,c⟫,⟪a,d⟫; ⟪a,b⟫,1,⟪b,c⟫,⟪b,d⟫;
         ⟪a,c⟫,⟪b,c⟫,1,⟪c,d⟫; ⟪a,d⟫,⟪b,d⟫,⟪c,d⟫,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha,hb,hc,hd,
      real_inner_comm a b,real_inner_comm a c,real_inner_comm a d,real_inner_comm b c,
      real_inner_comm b d,real_inner_comm c d]
  have h := (Matrix.posSemidef_gram ℝ ![a,b,c,d]).det_nonneg
  rw [m,determinant] at h
  exact h

variable {ι : Type*} {S : Finset ι} {t : ι → ι → ℝ} {a b c d : ι}

theorem Realized.minor (h : Realized S t) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    0 ≤ det₃ (t a b) (t a c) (t b c) := by
  unfold det₃
  linarith only [h.triple ha hb hc]

theorem Realized.quartet (h : Realized S t)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    0 ≤ det₄ (t a b) (t a c) (t a d) (t b c) (t b d) (t c d) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact fourGram (hu _ ha) (hu _ hb) (hu _ hc) (hu _ hd)

def capSlack (cap x : ℝ) : ℝ := (1+x)*(cap-x)

theorem Realized.floor (h : Realized S t) (ha : a ∈ S) (hb : b ∈ S) :
    -1 ≤ t a b := by
  obtain ⟨u,hu,rfl⟩ := h
  have q := abs_real_inner_le_norm (u a) (u b)
  rw [hu a ha,hu b hb,one_mul] at q
  exact (abs_le.mp q).1

theorem Realized.slack {cap : ℝ} (h : Realized S t) (ha : a ∈ S) (hb : b ∈ S)
    (bnd : t a b ≤ cap) : 0 ≤ capSlack cap (t a b) :=
  mul_nonneg (by linarith only [h.floor ha hb]) (sub_nonneg.mpr bnd)

/-- Elementary symmetric polynomials by the one-variable recurrence. -/
def elementary : List ℝ → ℕ → ℝ
  | [], n => if n = 0 then 1 else 0
  | _::_, 0 => 1
  | x::xs, n+1 => elementary xs (n+1) + x * elementary xs n

theorem nonneg_elementary {xs : List ℝ} (h : ∀ x ∈ xs, 0 ≤ x) (n : ℕ) :
    0 ≤ elementary xs n := by
  induction xs generalizing n with
  | nil => cases n <;> simp [elementary]
  | cons x xs ih =>
    have g := ih fun y hy => h y (by simp [hy])
    cases n with
    | zero => simp [elementary]
    | succ n => exact add_nonneg (g _) (mul_nonneg (h x (by simp)) (g _))

def minors (x y z u v w : ℝ) : List ℝ :=
  [det₃ x y u,det₃ x z v,det₃ y z w,det₃ u v w]

theorem Realized.minors_nonneg (h : Realized S t)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (n : ℕ) :
    0 ≤ elementary (minors (t a b) (t a c) (t a d) (t b c) (t b d) (t c d)) n := by
  apply nonneg_elementary
  simp only [minors,List.mem_cons,List.not_mem_nil,or_false]
  rintro k (rfl|rfl|rfl|rfl)
  · exact h.minor ha hb hc
  · exact h.minor ha hb hd
  · exact h.minor ha hc hd
  · exact h.minor hb hc hd

theorem Realized.edges_nonneg {cap : ℝ} (h : Realized S t)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ab : t a b ≤ cap) (ac : t a c ≤ cap) (ad : t a d ≤ cap)
    (bc : t b c ≤ cap) (bd : t b d ≤ cap) (cd : t c d ≤ cap) (n : ℕ) :
    0 ≤ elementary ([t a b,t a c,t a d,t b c,t b d,t c d].map (capSlack cap)) n := by
  apply nonneg_elementary
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  rintro k (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact h.slack ha hb ab
  · exact h.slack ha hc ac
  · exact h.slack ha hd ad
  · exact h.slack hb hc bc
  · exact h.slack hb hd bd
  · exact h.slack hc hd cd

end D4.Physical
