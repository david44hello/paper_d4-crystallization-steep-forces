-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ZonalAlgebra

@[expose] public section

/-! A finite sum of squares is preserved by the harmonic raising operation. -/

noncomputable section
namespace D4
namespace Zonal

open Finset
variable {d : ℕ}

def Gram (k : K d) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (w : ι → ℝ) (f : ι → V d → ℝ),
    (∀ j, 0 ≤ w j) ∧ (∀ j, Poly (f j)) ∧
    ∀ x y, k x y = ∑ j ∈ s, w j * (f j x * f j y)

theorem Gram.one : Gram (Jet.scalar (d:=d) 1).v := by
  refine ⟨Unit, {()}, fun _ => 1, fun _ _ => 1, fun _ => zero_le_one,
    fun _ => Poly.scalar 1, ?_⟩
  intro x y
  simp [Jet.scalar]

theorem Gram.weighted {k : K d} (h : Gram k) {τ : Type*} (p : Finset τ)
    (x : τ → V d) (a : τ → ℝ) : 0 ≤ ∑ i ∈ p, ∑ j ∈ p, a i * a j * k (x i) (x j) := by
  obtain ⟨ι,s,w,f,hw,_,val⟩ := h
  have eq : (∑ i ∈ p, ∑ j ∈ p, a i * a j * k (x i) (x j)) =
      ∑ t ∈ s, w t * (∑ i ∈ p, a i * f t (x i))^2 := by
    calc
      _ = ∑ i ∈ p, ∑ t ∈ s, ∑ j ∈ p, a i * a j * (w t * (f t (x i) * f t (x j))) := by
        apply sum_congr rfl
        intro i _
        simp only [val,mul_sum]
        exact sum_comm
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        rw [pow_two, sum_mul_sum, mul_sum]
        apply sum_congr rfl
        intro i _
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
  rw [eq]
  exact sum_nonneg fun t _ => mul_nonneg (hw t) (sq_nonneg _)

namespace Jet
variable (A : Jet d)

def leftRad (x y : V d) := ∑ i, x i * A.l i x y
def rightRad (x y : V d) := ∑ i, y i * A.r i x y
def leftCross (x y : V d) := ∑ i, y i * A.l i x y
def rightCross (x y : V d) := ∑ i, x i * A.r i x y
def trace (x y : V d) := ∑ i, A.m i x y

def raise (a c : ℝ) (x y : V d) := a *
  (xy x y * A.v x y - c * len x * A.leftCross x y - c * len y * A.rightCross x y +
    c^2 * len x * len y * A.trace x y)

end Jet

theorem Gram.raise {A : Jet d} (h : Gram A.v) (ok : Valid A)
    {a : ℝ} (ha : 0 ≤ a) (c : ℝ) : Gram (A.raise a c) := by
  obtain ⟨ι,s,w,f,hw,hf,val⟩ := h
  choose g hg der using fun (i : Fin d) (j : ι) => (hf j).exists_pd i
  have l (i : Fin d) (x y : V d) :
      A.l i x y = ∑ j ∈ s, w j * (g i j x * f j y) := by
    have p := ok.left i x y
    simp_rw [val] at p
    exact p.unique (HasDerivAt.fun_sum (u:=s) fun j _ =>
      ((der i j x).mul_const (f j y)).const_mul (w j))
  have r (i : Fin d) (x y : V d) :
      A.r i x y = ∑ j ∈ s, w j * (f j x * g i j y) := by
    have p := ok.right i x y
    simp_rw [val] at p
    exact p.unique (HasDerivAt.fun_sum (u:=s) fun j _ =>
      ((der i j y).const_mul (f j x)).const_mul (w j))
  have m (i : Fin d) (x y : V d) :
      A.m i x y = ∑ j ∈ s, w j * (g i j x * g i j y) := by
    have p := ok.mixed i x y
    simp_rw [l] at p
    exact p.unique (HasDerivAt.fun_sum (u:=s) fun j _ =>
      ((der i j y).const_mul (g i j x)).const_mul (w j))
  refine ⟨Fin d × ι, univ ×ˢ s, fun ij => a*w ij.2,
    fun ij x => x ij.1*f ij.2 x - c*len x*g ij.1 ij.2 x,
    fun ij => mul_nonneg ha (hw _), fun ij => ?_, ?_⟩
  · exact ((Poly.coord ij.1).mul (hf ij.2)).sub
      (((Poly.scalar c).mul Poly.sqLen).mul (hg ij.1 ij.2))
  · intro x y
    unfold Jet.raise xy Jet.leftCross Jet.rightCross Jet.trace
    rw [sum_product, sum_mul, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib,
      ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [val, l, r, m]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring

end Zonal
end D4
