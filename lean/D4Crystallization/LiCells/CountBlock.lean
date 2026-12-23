-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountTable
public import D4Crystallization.LiCells.CountBits
public import D4Crystallization.LiCells.CountFloor

@[expose] public section

/-! Common same-label, doubled-label and omitted-leg pivot forms.
    Gram blocks are packed as in CountTable, on scale 2^192. -/
noncomputable section
namespace D4
namespace Block
open Finset

abbrev Bank := ℕ → Array ℤ
def den : ℝ := 6277101735386680763835789423207666416102355444464034512896
def single (k : ℕ) := 9-k
def double (k : ℕ) := 2*(9-k)
def valid (N : ℕ) (size : ℕ → ℕ) (F : Bank) : Prop :=
  ∀ k ∈ range N, Zonal.PSD (range (size k)) (Table.value den (F k))

def form (n : ℕ) (m : Array ℤ) (u v : ℕ → ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, u i * v j * Table.value den m i j

lemma symmetric (n : ℕ) (m : Array ℤ) (u v : ℕ → ℝ) :
    form n m u v = form n m v u := by
  unfold form
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Table.value,Table.value,Table.get_symm m j i,mul_comm (u j) (v i)]

def leg (k : ℕ) (c x : ℝ) (b : Bool) (i : ℕ) : ℝ :=
  if i < 9-k then
    if b then 0 else Zonal.solid 3 (Short.unit c x) 1 i
  else
    if b then Zonal.solid 3 (Short.unit c x) 1 (i-(9-k)) else 0

def transverse (size : ℕ → ℕ) (F : Bank) (u v : ℝ) (a b : Bool) (x y t : ℝ) :=
  ∑ k ∈ range 9, Physical.angularKernel k x y t *
    form (size k) (F k) (leg k u x a) (leg k v y b)

lemma transverse_symm (size : ℕ → ℕ) (F : Bank) (u v : ℝ) (a b : Bool) (x y t : ℝ) :
    transverse size F u v a b x y t = transverse size F v u b a y x t := by
  refine sum_congr rfl fun k _ => ?_
  rw [symmetric,Physical.angularKernel,Physical.angularKernel,mul_comm x y,
    mul_comm (1-x^2) (1-y^2)]

variable {ι : Type*} {S T : Finset ι} {t : ι → ι → ℝ} {r : ι} {size : ℕ → ℕ} {F : Bank}

lemma transversePSD (phys : Physical.Realized S t) (hr : r ∈ S) (s : T ⊆ S)
    (h : valid 9 size F) (u : ι → ℝ) (a : ι → Bool) :
    Zonal.PSD T (fun i j =>
      transverse size F (u i) (u j) (a i) (a j) (t r i) (t r j) (t i j)) := by
  refine phys.pivot (T:=range 9) (F:=fun r k i j => form (size k) (F k)
    (leg k (u i) (t r i) (a i)) (leg k (u j) (t r j) (a j))) hr s ?_
  intro k hk
  exact (h k hk).bilinear T (fun i => leg k (u i) (t r i) (a i))

def both (k : ℕ) (c x w : ℝ) (i : ℕ) :=
  w * leg k c x false i + (1-w)*leg k c x true i

lemma mixForm (n k : ℕ) (m : Array ℤ) (c x y w z : ℝ) :
    Bits.rect w z (fun a b => form n m (leg k c x a) (leg k c y b)) =
    form n m (both k c x w) (both k c y z) := by
  simp only [Bits.rect,Bits.avg,form,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold both; ring

lemma mixTerms (size : ℕ → ℕ) (F : Bank) (c x y t w z : ℝ) :
    Bits.rect w z (fun a b => transverse size F c c a b x y t) =
      ∑ k ∈ range 9, Physical.angularKernel k x y t *
        form (size k) (F k) (both k c x w) (both k c y z) := by
  simp only [Bits.rect,Bits.avg,transverse,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← mixForm]
  unfold Bits.rect Bits.avg
  ring

lemma mixPSD (phys : Physical.Realized S t) (hr : r ∈ S) (s : T ⊆ S)
    (h : valid 9 size F) (c : ℝ) (w : ι → ℝ) :
    Zonal.PSD T (fun i j => Bits.rect (w i) (w j)
      (fun a b => transverse size F c c a b (t r i) (t r j) (t i j))) := by
  simp_rw [mixTerms]
  refine phys.pivot (T:=range 9) (F:=fun r k i j => form (size k) (F k)
    (both k c (t r i) (w i)) (both k c (t r j) (w j))) hr s ?_
  intro k hk
  exact (h k hk).bilinear T (fun i => both k c (t r i) (w i))

def full (F₀ F₁ : Bank) (w z v x y t : ℝ) :=
  Bits.box w z v (fun i a b => transverse double (if i then F₁ else F₀)
    (3/4) (3/4) a b x y t)

lemma fullPSD (phys : Physical.Realized S t) (hr : r ∈ S) (s : T ⊆ S)
    {F₀ F₁ : Bank} (h₀ : valid 9 double F₀) (h₁ : valid 9 double F₁)
    (w : ι → ℝ) (a : 0 ≤ w r) (b : w r ≤ 1) :
    Zonal.PSD T (fun i j => full F₀ F₁ (w r) (w i) (w j) (t r i) (t r j) (t i j)) :=
  ((mixPSD phys hr s h₀ (3/4) w).scale a).add
    ((mixPSD phys hr s h₁ (3/4) w).scale (sub_nonneg.mpr b))

end Block
end D4
