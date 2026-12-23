-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Radial part of the four-dimensional local count. Work with the
    inward fraction b = (R-d)/(R-2). The rim b = 0 can be dropped.
    All sums are finite. -/

noncomputable section
namespace D4
open Finset
variable {ι : Type*}

def R : ℝ := Real.sqrt 8
def rad (b : ℝ) : ℝ := R - (R-2)*b
def cap (u v : ℝ) := (u^2+v^2-4)/(2*u*v)

lemma radSquare : R^2 = 8 := Real.sq_sqrt (by norm_num)
lemma radLow : 2.82842 < R := by
  unfold R
  exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)

lemma radHigh : R < 2.82843 := by
  unfold R
  exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

lemma radRange {x : ℝ} (h : 0 ≤ x) (g : x ≤ 1) : 2 ≤ rad x ∧ rad x ≤ R := by
  unfold rad
  constructor <;> nlinarith [radLow]

lemma radOrder {x y : ℝ} (h : x ≤ y) : rad y ≤ rad x := by
  unfold rad
  nlinarith [radLow]

lemma capSymm (u v : ℝ) : cap u v = cap v u := by
  unfold cap
  rw [add_comm (u^2), mul_right_comm]

lemma capLeft {u v z : ℝ} (a : 2 ≤ u) (b : u ≤ v)
    (c : 2 ≤ z) (d : z ≤ R) : cap u z ≤ cap v z := by
  have hu : 0 < u := by linarith
  have hv : 0 < v := by linarith
  have hz : 0 < z := by linarith
  have h : 0 ≤ u*v+4-z^2 := by
    nlinarith [radSquare]
  unfold cap
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr b) h]

lemma capRight {u v z : ℝ} (a : 2 ≤ u) (b : u ≤ v)
    (c : 2 ≤ z) (d : z ≤ R) : cap z u ≤ cap z v := by
  rw [capSymm z u, capSymm z v]
  exact capLeft a b c d

lemma capBoth {u v y z : ℝ} (a : 2 ≤ u) (b : 2 ≤ v)
    (c : u ≤ y) (d : v ≤ z) (e : v ≤ R) (f : y ≤ R) : cap u v ≤ cap y z :=
  (capLeft a c b e).trans (capRight b d (a.trans c) f)


lemma capPair {x y : ℝ} (a : 2 ≤ x) (b : 2 ≤ y) :
    4 * cap x y ≤ x+y-2 := by
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  unfold cap
  field_simp
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b))
    (show 0 ≤ x+y+2 by linarith)]

lemma capChord {u x y a : ℝ} (hu : 2 ≤ u) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : a ≤ 1) :
    cap u ((1-a)*x+a*y) ≤ (1-a)*cap u x + a*cap u y := by
  have hu' : 0 < u := by linarith
  have hw : 0 < (1-a)*x+a*y := by
    rcases ha.eq_or_lt with h|h
    · rw [← h]
      simpa using hx
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hb) hx.le) (mul_pos h hy)
  have cert := mul_nonneg (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hb))
    (show 0 ≤ u^2 - 4 by nlinarith)) (sq_nonneg (x-y))
  unfold cap
  field_simp
  linarith only [cert]

/-- One condition on the amplitudes suffices to obtain all the mixed caps. -/
lemma capMarked {b e U k a b₀ b₁ : ℝ} (bi : 0 ≤ b) (bj : b ≤ 1)
    (ei : 0 ≤ e) (ej : e ≤ 1) (hU : rad b ≤ U) (uR : U ≤ R)
    (kl : k ≤ 1)
    (lo : 0 ≤ a) (hi : a ≤ 1) (ab : k*a ≤ e)
    (end₀ : cap U 2.82843 ≤ b₀)
    (end₁ : cap U (2.82843-0.82842*k) ≤ b₁) :
    cap (rad b) (rad e) ≤ (1-a)*b₀+a*b₁ := by
  have xp := (radRange bi bj).1
  have yp := (radRange ei ej).1
  have v : rad e ≤ (1-a)*2.82843+a*(2.82843-0.82842*k) := by
    unfold rad
    nlinarith [radLow, radHigh]
  refine (capBoth xp yp hU v (radRange ei ej).2 uR).trans ?_
  refine (capChord (xp.trans hU) (by norm_num) (by linarith) lo hi).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left end₀ (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_left end₁ lo)

def mass (S : Finset ι) (b : ι → ℝ) := ∑ i ∈ S, (b i)^3

/-- The angular array is fixed. Realizability as dot products in dimension
    four is used by the certificate hypotheses, outside this definition. -/
structure Feasible (S : Finset ι) (t : ι → ι → ℝ) (b : ι → ℝ) : Prop where
  pos : ∀ i ∈ S, 0 < b i
  top : ∀ i ∈ S, b i ≤ 1
  sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → t i j ≤ cap (rad (b i)) (rad (b j))

lemma scaleCube (m : ℝ) (hm : 24 ≤ m) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ z^3*m = 24 := by
  have hin : (24:ℝ) ∈ Set.Icc ((0:ℝ)^3*m) ((1:ℝ)^3*m) := by simp [hm]
  have cont : ContinuousOn (fun x : ℝ => x^3*m) (Set.Icc 0 1) :=
    ((continuous_id.pow 3).mul continuous_const).continuousOn
  obtain ⟨z,⟨h₁,h₂⟩,eq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) cont hin
  refine ⟨z, h₁.lt_of_ne ?_, h₂, eq⟩
  intro e
  subst z
  norm_num at eq

lemma rescale {S : Finset ι} {t : ι → ι → ℝ} {b : ι → ℝ}
    (f : Feasible S t b) (z : ℝ) (hp : 0 < z) (hu : z ≤ 1) :
    Feasible S t (fun i => z*b i) ∧ mass S (fun i => z*b i) = z^3 * mass S b := by
  have small (i : ι) (h : i ∈ S) : z*b i ≤ b i :=
    mul_le_of_le_one_left (f.pos i h).le hu
  refine ⟨⟨fun i h => mul_pos hp (f.pos i h),
    fun i h => (small i h).trans (f.top i h), ?_⟩, ?_⟩
  · intro i hi j hj ne
    have x := radRange (f.pos i hi).le (f.top i hi)
    have y := radRange (f.pos j hj).le (f.top j hj)
    have u := radRange (mul_pos hp (f.pos i hi)).le ((small i hi).trans (f.top i hi))
    exact (f.sep i hi j hj ne).trans (capBoth x.1 y.1 (radOrder (small i hi))
      (radOrder (small j hj)) y.2 u.2)
  · simp [mass, mul_pow, Finset.mul_sum]

lemma many {S : Finset ι} {t : ι → ι → ℝ} {b : ι → ℝ}
    (f : Feasible S t b) (hm : mass S b = 24) : 24 ≤ S.card := by
  have v := sum_le_card_nsmul S (fun i => (b i)^3) 1 (by
    intro i hi
    simpa using pow_le_pow_left₀ (f.pos i hi).le (f.top i hi) 3)
  unfold mass at hm
  rw [hm] at v
  simp only [nsmul_eq_mul, mul_one] at v
  exact_mod_cast v

variable [DecidableEq ι]

lemma nearest (b : ι → ℝ) (n : ℕ) (S : Finset ι) (h : n ≤ S.card) :
    ∃ P Q : Finset ι, P ∪ Q = S ∧ Disjoint P Q ∧ P.card = n ∧
      ∀ i ∈ P, ∀ j ∈ Q, b j ≤ b i := by
  induction n generalizing S with
  | zero => exact ⟨∅, S, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx, max⟩ := S.exists_max_image b (card_pos.mp (by omega))
    obtain ⟨P,Q,part,dis,cnt,ord⟩ := ih (S.erase x) (by
      rw [card_erase_of_mem hx]
      omega)
    have avoid : x ∉ P ∪ Q := by rw [part]; simp
    simp only [mem_union,not_or] at avoid
    have sub : Q ⊆ S := by
      calc
        Q ⊆ P ∪ Q := subset_union_right
        _ = S.erase x := part
        _ ⊆ S := erase_subset x S
    refine ⟨insert x P,Q,?_,?_,?_,?_⟩
    · rw [insert_union, part, insert_erase hx]
    · exact disjoint_insert_left.mpr ⟨avoid.2,dis⟩
    · rw [card_insert_of_notMem avoid.1, cnt]
    · intro i hi j hj
      rcases mem_insert.mp hi with e|e
      · subst i
        exact max j (sub hj)
      · exact ord i e j hj

end D4
