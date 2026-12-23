-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PivotKernel

@[expose] public section

/-!
# Ordered three-point and free-site sums

A leg feature map is arbitrary. This accommodates interpolation bits, mixed
leg bases, and amplitudes. A pivot uses an arbitrary nonnegative scaling
and any leg set, including the set of all other sites or only the inner
sites. No disjointness, positivity of individual angular values, or division
by leg length is used in the addition formula.
-/

noncomputable section
namespace D4
namespace Zonal
open Finset
variable {ι : Type*} {s : Finset ι}

theorem PSD.add {f g : ι → ι → ℝ} (h : PSD s f) (k : PSD s g) :
    PSD s (fun i j => f i j + g i j) := by
  intro a
  simp only [mul_add, sum_add_distrib]
  exact add_nonneg (h a) (k a)

theorem PSD.scale {f : ι → ι → ℝ} (h : PSD s f) {c : ℝ} (p : 0 ≤ c) :
    PSD s (fun i j => c*f i j) := by
  intro a
  have eq : (∑ i ∈ s, ∑ j ∈ s, a i * a j * (c*f i j)) =
      c * ∑ i ∈ s, ∑ j ∈ s, a i * a j * f i j := by
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq]
  exact mul_nonneg p (h a)

theorem PSD.blend {f g : ι → ι → ℝ} (h : PSD s f) (k : PSD s g)
    {b : ℝ} (p : 0 ≤ b) (q : b ≤ 1) :
    PSD s (fun i j => (1-b)*f i j + b*g i j) :=
  (h.scale (sub_nonneg.mpr q)).add (k.scale p)

theorem PSD.sum {α : Type*} {T : Finset α} {f : α → ι → ι → ℝ}
    (h : ∀ r ∈ T, PSD s (f r)) :
    PSD s (fun i j => ∑ r ∈ T, f r i j) := by
  intro a
  have eq : (∑ i ∈ s, ∑ j ∈ s, a i*a j*(∑ r ∈ T, f r i j)) =
      ∑ r ∈ T, ∑ i ∈ s, ∑ j ∈ s, a i*a j*f r i j := by
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [eq]
  exact sum_nonneg fun r hr => h r hr a

theorem PSD.square (s : Finset ι) (p : ι → ℝ) : PSD s (fun i j => p i*p j) := by
  intro a
  calc
    _ ≤ (∑ i ∈ s, a i * p i)^2 := sq_nonneg _
    _ = _ := by
      rw [pow_two,sum_mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem PSD.factor {α : Type*} (J : Finset α) (L : ι → α → ℝ) :
    PSD s (fun i j => ∑ k ∈ J, L i k*L j k) :=
  PSD.sum (f:=fun k i j => L i k*L j k) fun k _ => PSD.square s fun i => L i k

end Zonal

namespace Physical
open Finset Zonal
open scoped RealInnerProductSpace
variable {ι : Type*} {S : Finset ι} {u : ι → E} {t : ι → ι → ℝ}

/-- Cosine realization on a finite support. -/
def Realized (S : Finset ι) (t : ι → ι → ℝ) : Prop :=
  ∃ u : ι → E, (∀ i ∈ S, ‖u i‖ = 1) ∧ t = fun i j => ⟪u i,u j⟫

theorem support_realized (s : Finset E) (o : E) :
    Realized (support s o) (cosine o) := ⟨direction o, all_unit s o, rfl⟩

theorem Realized.sub (h : Realized S t) {P : Finset ι} (p : P ⊆ S) : Realized P t := by
  obtain ⟨u,one,rfl⟩ := h
  exact ⟨u,fun i hi => one i (p hi),rfl⟩

theorem Realized.triple (h : Realized S t) {i j k : ι}
    (a : i ∈ S) (b : j ∈ S) (c : k ∈ S) :
    0 ≤ 1 + 2*t i j*t i k*t j k - (t i j)^2 - (t i k)^2 - (t j k)^2 := by
  obtain ⟨u,one,rfl⟩ := h
  exact threeGram (one i a) (one j b) (one k c)

def pivotForm (T : Finset ℕ) (t : ι → ι → ℝ)
    (F : ι → ℕ → ι → ι → ℝ) (i j k : ι) : ℝ :=
  ∑ n ∈ T, angularKernel n (t i j) (t i k) (t j k)*F i n j k

theorem Realized.pivot (h : Realized S t) {T : Finset ℕ} {F : ι → ℕ → ι → ι → ℝ}
    {i : ι} (hi : i ∈ S) {P : Finset ι} (sub : P ⊆ S)
    (hf : ∀ n ∈ T, PSD P (F i n)) :
    PSD P (pivotForm T t F i) := by
  obtain ⟨u,one,rfl⟩ := h
  exact PSD.sum (f:=fun n j k => angularKernel n ⟪u i,u j⟫ ⟪u i,u k⟫ ⟪u j,u k⟫ * F i n j k)
    fun n hn => pivot_product (one i hi) (fun j hj => one j (sub hj)) (hf n hn) n

end Physical
end D4
