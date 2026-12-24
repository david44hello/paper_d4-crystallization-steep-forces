-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LabelledPoints
public import D4Crystallization.LiCells.CellCongruence
public import D4Crystallization.LiCells.SphereGram

@[expose] public section

/-! A squared-distance table is feasible exactly when the cutoff matrix
is positive definite, its diagonal is zero before the transform and the
contact bounds hold. The score is independent of the realization.
A layout numbers the edges of a k-site table; `fourLayout` is the one
used for four-site cells.
Paper: simplex facts used for the score `eq:score` and the splits of `signs:split`.
-/
noncomputable section
namespace D4.Cell.SphereGram
open Filter Set Metric
open scoped Classical Topology RealInnerProductSpace

variable {I : Type*} [Fintype I] {D : I → I → ℝ} {v : I → E}

def sizeOK (I : Type*) [Fintype I] := Fintype.card I = 4 ∨ Fintype.card I = 5

theorem inhabited (m : sizeOK I) : Nonempty I :=
  Fintype.card_pos_iff.mp (by unfold sizeOK at m; omega)

structure Fits (D : I → I → ℝ) : Prop where
  diag : ∀ i, D i i = 0
  contact : ∀ i j, i ≠ j → 4 ≤ D i j
  pd : (cap D).PosDef

structure CellOK (v : I → E) : Prop where
  sep : Separated v
  ok : legal (points v) (points v)

omit [Fintype I] in
theorem congr_dist {w : I → E} (eq : squareData v = squareData w) :
    ∀ i j, dist (v i) (v j) = dist (w i) (w j) := by
  intro i j
  have a : dist (v i) (v j)^2 = dist (w i) (w j)^2 := congrFun (congrFun eq i) j
  simpa only [Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt a

omit [Fintype I] in
theorem Fits.sep (h : Fits (squareData v)) : Separated v := by
  intro i j n
  have e := h.contact i j n
  unfold squareData at e
  nlinarith [dist_nonneg (x := v i) (y := v j)]

theorem Fits.small (h : Fits (squareData v)) (m : sizeOK I) : CellOK v := by
  have : Nonempty I := inhabited m
  obtain ⟨w,r,hr,hw,eq⟩ := realize m h.diag h.pd
  have e : squareData w = squareData v := funext fun i => funext (eq i)
  obtain ⟨f,hf⟩ := extend_sites w v (congr_dist e) Finset.univ
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨h.sep,Finset.Subset.refl _,⟨_,mem_points.mpr ⟨i,rfl⟩⟩,f 0,r,hr,?_⟩
  intro p hp
  obtain ⟨j,rfl⟩ := mem_points.mp hp
  rw [← hf j (Finset.mem_univ j),f.dist_map,dist_zero_left,hw]

theorem Fits.bounded (h : Fits D) (m : sizeOK I) :
    ∃ v : I → E, squareData v = D ∧ CellOK v ∧ ∀ i, ‖v i‖ ≤ 2 := by
  obtain ⟨w,r,hr,hw,eq⟩ := realize m h.diag h.pd
  have e : squareData w = D := funext fun i => funext (eq i)
  refine ⟨w,e,(e.symm ▸ h : Fits (squareData w)).small m,fun i => ?_⟩
  rw [hw]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

def score (D : I → I → ℝ) : ℝ :=
  if h : ∃ v : I → E, squareData v = D then fullScore (points h.choose) else 0

lemma score_eq {w : I → E} (e : squareData w = D) : score D = fullScore (points w) := by
  have h : ∃ v : I → E, squareData v = D := ⟨w,e⟩
  rw [score,dif_pos h]
  exact fullScore_congr h.choose w (congr_dist (h.choose_spec.trans e.symm))

theorem score_data (v : I → E) : score (squareData v) = fullScore (points v) :=
  score_eq (w := v) rfl

end D4.Cell.SphereGram

namespace D4.Cell
open SphereGram
open scoped Classical

abbrev Shape (n : ℕ) := Fin n → ℝ

/-- Numbering of the edges of a `k`-site table by `Fin n`. -/
structure Layout (k n : ℕ) where
  size : sizeOK (Fin k)
  slot : Fin k → Fin k → Fin n

namespace Layout
variable {k n : ℕ} (L : Layout k n)
def matrix (x : Shape n) (i j : Fin k) : ℝ :=
  if i = j then 0 else x (L.slot i j)

end Layout

def fourLayout : Layout 4 6 where
  size := Or.inl (Fintype.card_fin 4)
  slot := ![![0,0,1,2],![0,0,3,4],![1,3,0,5],![2,4,5,0]]

end D4.Cell
