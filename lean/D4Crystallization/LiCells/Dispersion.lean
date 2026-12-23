-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.Radial

@[expose] public section
/-! Exact mass and dispersion. The direction set is unchanged under normalization.
    The dispersion ceiling is an input from the full-support certificate. -/
noncomputable section
namespace D4
open Finset
variable {ι : Type*} [DecidableEq ι]

def spread (S : Finset ι) (b : ι → ℝ) :=
  ∑ i ∈ S, (b i)^3 * (1 - (b i)^3)

def loss (P : Finset ι) (b : ι → ℝ) :=
  ∑ i ∈ P, (1 - (b i)^3)

def sigma (P : Finset ι) (b : ι → ℝ) :=
  ∑ i ∈ P, (rad (b i) - 2)

structure Split (S P Q : Finset ι) (t : ι → ι → ℝ) (b : ι → ℝ) : Prop extends
    Feasible S t b where
  count : S.card ≤ 78
  exactMass : mass S b = 24
  part : P ∪ Q = S
  dis : Disjoint P Q
  size : P.card = 24
  ord : ∀ i ∈ P, ∀ j ∈ Q, b j ≤ b i

variable {S P Q : Finset ι} {t : ι → ι → ℝ} {b : ι → ℝ}

namespace Split
variable (h : Split S P Q t b)
include h

theorem inner (i : ι) (hi : i ∈ P) : i ∈ S := by
  rw [← h.part]
  exact mem_union_left _ hi

theorem outer (j : ι) (hj : j ∈ Q) : j ∈ S := by
  rw [← h.part]
  exact mem_union_right _ hj

theorem rest : Q.card ≤ 54 := by
  have k := card_union_of_disjoint h.dis
  rw [h.part, h.size] at k
  have := h.count
  omega

theorem weights (i : ι) (hi : i ∈ S) : 0 ≤ (b i)^3 ∧ (b i)^3 ≤ 1 := by
  have lp := (h.pos i hi).le
  exact ⟨pow_nonneg lp _, by simpa using pow_le_pow_left₀ lp (h.top i hi) 3⟩

theorem radBounds (i : ι) (hi : i ∈ S) : 2 ≤ rad (b i) ∧ rad (b i) ≤ R :=
  radRange (h.pos i hi).le (h.top i hi)

theorem lost (i : ι) (hi : i ∈ P) : 0 ≤ 1-(b i)^3 :=
  sub_nonneg.mpr (h.weights i (h.inner i hi)).2

theorem balance : mass Q b = loss P b := by
  have eq := h.exactMass
  unfold mass at eq ⊢
  rw [← h.part, sum_union h.dis] at eq
  unfold loss
  rw [sum_sub_distrib, sum_const, h.size]
  norm_num
  linarith


theorem radialCost (i : ι) (hi : i ∈ P) : 0 ≤ rad (b i) - 2 :=
  sub_nonneg.mpr (h.radBounds i (h.inner i hi)).1

theorem sigmaPos : 0 ≤ sigma P b := sum_nonneg h.radialCost

theorem oneRadius (i : ι) (hi : i ∈ P) : rad (b i) ≤ 2 + sigma P b := by
  have hs : rad (b i)-2 ≤ sigma P b := single_le_sum h.radialCost hi
  linarith

theorem pairRadius {i j : ι} (hi : i ∈ P) (hj : j ∈ P) (ij : i ≠ j) :
    rad (b i) + rad (b j) ≤ 4 + sigma P b := by
  have leg : rad (b j) - 2 ≤ ∑ k ∈ P.erase i, (rad (b k) - 2) :=
    single_le_sum (fun k hk => h.radialCost k (mem_of_mem_erase hk))
      (mem_erase.mpr ⟨Ne.symm ij,hj⟩)
  unfold sigma
  rw [← sum_erase_add P _ hi]
  linarith

theorem ppCap {c : ℝ} (hc : 2 + sigma P b ≤ 4*c)
    (i : ι) (hi : i ∈ P) (j : ι) (hj : j ∈ P) (ij : i ≠ j) :
    t i j ≤ c := by
  have u := h.inner i hi
  have v := h.inner j hj
  linarith only [h.sep i u j v ij, h.pairRadius hi hj ij,
    capPair (h.radBounds i u).1 (h.radBounds j v).1, hc]

theorem qqCap (i : ι) (hi : i ∈ Q) (j : ι) (hj : j ∈ Q) (ij : i ≠ j) :
    t i j ≤ 3/4 := by
  have u := h.outer i hi
  have v := h.outer j hj
  have x := h.radBounds i u
  have y := h.radBounds j v
  refine (h.sep i u j v ij).trans ((capBoth x.1 y.1 x.2 y.2 y.2 le_rfl).trans ?_)
  have hr : 0 < R := by linarith [radLow]
  unfold cap
  field_simp
  linarith only [radSquare]

/-- At exact mass, both groups consume precisely the same loss. -/
theorem dispersionLB {m d : ℝ}
    (first : ∀ i ∈ P, m ≤ (b i)^3) (last : ∀ i ∈ Q, (b i)^3 ≤ 1-d) :
    (m+d)*loss P b ≤ spread S b := by
  have p : m * loss P b ≤ spread P b := by
    rw [loss, mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (first i hi) (h.lost i hi)
  have q : d * mass Q b ≤ spread Q b := by
    rw [mass, mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_comm d]
    exact mul_le_mul_of_nonneg_left (by linarith only [last i hi]) (h.weights i (h.outer i hi)).1
  have z : spread S b = spread P b + spread Q b := by
    unfold spread
    rw [← h.part, sum_union h.dis]
  rw [add_mul, z]
  rw [h.balance] at q
  exact add_le_add p q

theorem low (bound : spread S b < 0.255) : loss P b < 0.16 := by
  obtain ⟨i,hi,hm⟩ := P.exists_min_image b (card_pos.mp (by rw [h.size]; norm_num))
  have ord := h.dispersionLB (m := (b i)^3) (d := 1-(b i)^3)
    (fun j hj => pow_le_pow_left₀ (h.pos i (h.inner i hi)).le (hm j hj) 3)
    (fun j hj => by
      have := pow_le_pow_left₀ (h.pos j (h.outer j hj)).le (h.ord i hi j hj) 3
      linarith)
  have lin : loss P b ≤ spread S b := by linarith
  by_contra! big
  have quad := h.dispersionLB (m := 1-loss P b) (d := 1-loss P b)
    (fun j hj => by
      have k : 1-(b j)^3 ≤ loss P b := single_le_sum h.lost hj
      linarith)
    (fun j hj => by
      have k : (b j)^3 ≤ mass Q b :=
        single_le_sum (fun k hk => (h.weights k (h.outer k hk)).1) hj
      rw [h.balance] at k
      linarith)
  have z := mul_nonneg (show 0 ≤ loss P b-0.16 by linarith)
    (show 0 ≤ 0.84-loss P b by linarith)
  linarith

/-- A rational linear substitute for the inverse cubic function. -/
theorem cost {m k : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k)
    (ht : m^3 < 1-loss P b) (rat : 0.82843 ≤ k*(1+m+m^2)) :
    sigma P b ≤ k*loss P b := by
  rw [sigma, loss, mul_sum]
  apply sum_le_sum
  intro i hi
  have w : 1-(b i)^3 ≤ loss P b := single_le_sum h.lost hi
  have lo : m ≤ b i := by
    by_contra! bad
    linarith only [ht, w, pow_le_pow_left₀ (h.pos i (h.inner i hi)).le bad.le 3]
  have top := h.top i (h.inner i hi)
  have H : R-2 ≤ k*(1+b i+(b i)^2) := by
    exact le_trans (by linarith only [radHigh, rat] : R-2 ≤ k*(1+m+m^2))
      (mul_le_mul_of_nonneg_left (by linarith only [lo, pow_le_pow_left₀ hm lo 2]) hk)
  unfold rad
  linarith only [mul_le_mul_of_nonneg_right H (sub_nonneg.mpr top)]

theorem first (h₁ : loss P b ≤ 0.08) : sigma P b ≤ 0.285 * loss P b :=
  h.cost (m := 0.972) (by norm_num) (by norm_num) (by linarith) (by norm_num)

theorem second (h₂ : loss P b ≤ 0.16) : sigma P b ≤ 0.294 * loss P b :=
  h.cost (m := 0.943) (by norm_num) (by norm_num) (by linarith) (by norm_num)
end Split

end D4
