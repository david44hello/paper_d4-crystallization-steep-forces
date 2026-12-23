-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.AngularBase
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! Counting distinct subsets for local energies, including weighted
    completions. These identities use arbitrary finite sets, even when
    some levels of their subset lattice are empty. -/
noncomputable section
namespace D4
namespace Incidence
open Finset
variable {ι : Type*} [DecidableEq ι]

theorem links (S : Finset ι) (k : ℕ) (f : Finset ι → Finset ι → ℝ) :
    (∑ T ∈ S.powersetCard (k+1), ∑ I ∈ T.powersetCard k, f T I) =
    ∑ I ∈ S.powersetCard k, ∑ j ∈ S \ I, f (insert j I) I := by
  have aux (T : Finset ι) (h : T ∈ S.powersetCard (k+1)) :
      T.powersetCard k = (S.powersetCard k).filter (· ⊆ T) := by
    have s := (mem_powersetCard.mp h).1
    ext I
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun w => ⟨⟨w.1.trans s,w.2⟩,w.1⟩,fun w => ⟨w.2,w.1.2⟩⟩
  calc
    _ = ∑ T ∈ S.powersetCard (k+1), ∑ I ∈ S.powersetCard k,
        if I ⊆ T then f T I else 0 :=
        sum_congr rfl fun T h => by rw [aux T h, sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun I h => ?_
      obtain ⟨sub,cnt⟩ := mem_powersetCard.mp h
      have inj : Set.InjOn (· ∪ I) ↑((S \ I).powersetCard (k+1-I.card)) := by
        intro a ha b hb e
        have d (x : Finset ι) (hx : x ∈ (S \ I).powersetCard (k+1-I.card)) :
            (x ∪ I) \ I = x :=
          union_sdiff_cancel_right
            (disjoint_of_subset_left (mem_powersetCard.mp hx).1 disjoint_sdiff_self_left)
        exact (d a ha).symm.trans ((congrArg (· \ I) e).trans (d b hb))
      rw [← sum_filter, filter_powersetCard_subset I S (k+1) sub (by omega),
        sum_image inj, cnt, show k+1-k=1 by omega, powersetCard_one, sum_map]
      exact sum_congr rfl fun j _ => by simp

theorem unweighted (S : Finset ι) (k : ℕ) (f : Finset ι → ℝ) :
    (∑ T ∈ S.powersetCard (k+1), ∑ I ∈ T.powersetCard k, f I) =
    ((S.card-k:ℕ):ℝ) * ∑ I ∈ S.powersetCard k, f I := by
  rw [links S k (fun _ I => f I),mul_sum]
  refine sum_congr rfl fun I h => ?_
  obtain ⟨sub,cnt⟩ := mem_powersetCard.mp h
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,cnt]

theorem weighted (S : Finset ι) (k : ℕ) (w : ι → ℝ) (f : Finset ι → ℝ) :
    (∑ T ∈ S.powersetCard (k+1), (∏ i ∈ T, w i) * ∑ I ∈ T.powersetCard k, f I) =
    ∑ I ∈ S.powersetCard k, (∏ i ∈ I, w i) *
      (((∑ i ∈ S, w i)-(∑ i ∈ I, w i))*f I) := by
  simp_rw [Finset.mul_sum]
  rw [links S k (fun T I => (∏ i ∈ T, w i) * f I)]
  refine sum_congr rfl fun I h => ?_
  have sub := (mem_powersetCard.mp h).1
  rw [← sum_sdiff_eq_sub sub, sum_mul, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [prod_insert (mem_sdiff.mp hj).2]
  ring

omit [DecidableEq ι] in
theorem sumOne (S : Finset ι) (f : Finset ι → ℝ) :
    (∑ I ∈ S.powersetCard 1, f I) = ∑ i ∈ S, f {i} := by
  rw [powersetCard_one,sum_map]; rfl

theorem sumPairs (S : Finset ι) (f : Finset ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, f {i,j}) = 2 * ∑ I ∈ S.powersetCard 2, f I := by
  have e := links S 1 (fun T _ => f T)
  rw [sumOne] at e
  have d (T : Finset ι) (h : T ∈ S.powersetCard 2) :
      (∑ _I ∈ T.powersetCard 1, f T) = 2*f T := by
    rw [sum_const,nsmul_eq_mul,card_powersetCard,(mem_powersetCard.mp h).2]
    norm_num
  symm
  rw [mul_sum,← sum_congr rfl d,e]
  refine sum_congr rfl fun i _ => ?_
  rw [sdiff_singleton_eq_erase]
  exact sum_congr rfl fun j _ => by rw [pair_comm]

theorem pairWeight (S : Finset ι) (w : ι → ℝ) :
    2 * (∑ I ∈ S.powersetCard 2, ∏ i ∈ I, w i) =
      (∑ i ∈ S, w i)^2 - norm2 S w := by
  rw [← sumPairs S (fun I => ∏ i ∈ I, w i), sq, sum_mul, norm2, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_erase_add S w hi,mul_add]
  have e : (∑ j ∈ S.erase i, ∏ k ∈ ({i,j}:Finset ι), w k) =
      (∑ j ∈ S.erase i, w j) * w i := by
    rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [prod_insert (by simp [Ne.symm (mem_erase.mp hj).1]),prod_singleton,mul_comm]
  linarith only [e]

theorem nextWeight (S : Finset ι) (w : ι → ℝ) (k : ℕ) (wp : ∀ i ∈ S, 0 ≤ w i) :
    ((k:ℝ)+1) * (∑ T ∈ S.powersetCard (k+1), ∏ i ∈ T, w i) ≤
      (∑ i ∈ S, w i) * (∑ I ∈ S.powersetCard k, ∏ i ∈ I, w i) := by
  have step := weighted S k w (fun _ => 1)
  calc
    _ = ∑ T ∈ S.powersetCard (k+1), (∏ i ∈ T, w i) * ∑ _I ∈ T.powersetCard k, (1:ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun T h => ?_
      rw [sum_const,nsmul_eq_mul,card_powersetCard,(mem_powersetCard.mp h).2,
        Nat.choose_succ_self_right,mul_one,mul_comm]
      push_cast
      rfl
    _ ≤ _ := by
      rw [step, mul_sum]
      apply sum_le_sum
      intro I hI
      have p : ∀ i ∈ I, 0 ≤ w i := fun i hi => wp i ((mem_powersetCard.mp hI).1 hi)
      rw [mul_one,mul_comm (∑ i ∈ S, w i)]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (sum_nonneg p)) (prod_nonneg p)

theorem weightCosts {S : Finset ι} {w : ι → ℝ}
    (wp : ∀ i ∈ S, 0 ≤ w i) (a : (∑ i ∈ S, w i) = 24) :
    (∑ I ∈ S.powersetCard 2, ∏ i ∈ I, w i) ≤ 288 ∧
    (∑ I ∈ S.powersetCard 3, ∏ i ∈ I, w i) ≤ 2304 ∧
    (∑ I ∈ S.powersetCard 4, ∏ i ∈ I, w i) ≤ 13824 := by
  have x := pairWeight S w
  have y := nextWeight S w 2 wp
  have z := nextWeight S w 3 wp
  rw [a] at x y z
  norm_num at x y z
  refine ⟨?_,?_,?_⟩ <;> linarith only [x,y,z,normNonneg S w]

end Incidence
end D4
