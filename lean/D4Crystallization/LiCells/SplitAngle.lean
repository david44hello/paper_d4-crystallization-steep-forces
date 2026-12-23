-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SplitPartition
public import D4Crystallization.LiCells.AngleScale

@[expose] public section

/-! A piece that omits either endpoint stays away from its midpoint.
Taking both endpoints equal treats a vertex in the same proof.
Paper: cells as unions of simplices, `signs:split` and `signs:double`.
-/
noncomputable section
namespace D4.Cell.Flag.Split
open MeasureTheory Deformation Finset Filter Metric
open scoped Classical Topology

variable {B : Basis4} {A S : Finset E} {c p q i x : E} {r : ℝ}

lemma stalled_contracts (h : Base A x) : Contracts (stalled A) x := by
  have e : positive A ∅ = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨_,_,_,_,_,_,m,_⟩
    exact m
  simpa only [mixed_eq,e,Set.union_empty] using h.contracts ∅

lemma midpoint_base (hp : p ∈ A) (hq : q ∈ A) : Base A (midpoint ℝ p q) := by
  obtain ⟨a,ha,ma,pa⟩ := base_site hp
  obtain ⟨b,hb,mb,pb⟩ := base_site hq
  refine ⟨fun i => (1/2:ℝ) * (a i + b i),fun j hj =>
    mul_nonneg (by norm_num) (add_nonneg (ha j hj) (hb j hj)),?_,?_⟩
  · rw [← mul_sum,sum_add_distrib,ma,mb]
    norm_num
  · simp only [mul_smul,← smul_sum,add_smul,sum_add_distrib,← pa,← pb,
      midpoint_eq_smul_add,invOf_eq_inv,one_div]

lemma midpoint_omit (sz : 2 < S.card) (p q : E) :
    ∃ j ∈ S, j ≠ p ∧ j ≠ q := by
  obtain ⟨j,hj,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p,q} : Finset E).card < S.card from card_le_two.trans_lt sz)
  exact ⟨j,hj,by simpa using n⟩

lemma midpoint_coord (fr : points B = A) (hp : p ∈ A) (hq : q ∈ A) (hi : i ∈ A) :
    coord B i (midpoint ℝ p q) =
    ((if i = p then 1 else 0)+(if i = q then 1 else 0))/2 := by
  rw [AffineMap.map_midpoint,midpoint_eq_smul_add,invOf_eq_inv,smul_eq_mul,
    coord_site fr hi hp,coord_site fr hi hq]
  ring

lemma missing_angle (fr : Spans A) (sub : S ⊆ A) (ctr : Centre S c r)
    (sz : 2 < S.card) (hp : p ∈ S) (hq : q ∈ S) (hi : i ∈ S) (miss : i = p ∨ i = q) :
    Tendsto (fun n => aperture (stalled (replaceAt A i c)) (midpoint ℝ p q) (sampleRadius n))
      atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := fr
  obtain ⟨j,hj,jp,jq⟩ := midpoint_omit sz p q
  have ne : i ≠ j := by rcases miss with rfl | rfl; exact jp.symm; exact jq.symm
  let f (x : E) := coord B j x * bary S c i
  let g (x : E) := coord B i x * bary S c j
  have op : IsOpen {x : E | f x < g x} :=
    isOpen_lt ((coord B j).continuous_of_finiteDimensional.mul continuous_const)
      ((coord B i).continuous_of_finiteDimensional.mul continuous_const)
  have ok : midpoint ℝ p q ∈ {x : E | f x < g x} := by
    change f _ < g _
    unfold f g
    rw [midpoint_coord hB (sub hp) (sub hq) (sub hj),if_neg jp,if_neg jq,
      midpoint_coord hB (sub hp) (sub hq) (sub hi)]
    have w := (bary_spec ctr).1 j hj
    split_ifs <;> first | linarith only [w] | tauto
  obtain ⟨δ,hδ,m⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds ok)
  apply tendsto_const_nhds.congr'
  filter_upwards [sample_zero.eventually (gt_mem_nhds hδ)] with n hn
  have e : stalled (replaceAt A i c) ∩ closedBall (midpoint ℝ p q) (sampleRadius n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨hx,hb⟩
    have z : f x < g x := m (mem_ball.mpr ((mem_closedBall.mp hb).trans_lt hn))
    exact z.not_ge (child_cmp hB sub ctr hi hj ne hx).le
  simp [aperture,e]

lemma keep {p i c : E} (sub : S ⊆ A) (m : p ∈ S.erase i) :
    p ∈ replaceAt A i c :=
  mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp m).1,sub (mem_erase.mp m).2⟩)

lemma midpoint_angles (fr : Spans A) (sub : S ⊆ A) (ctr : Centre S c r)
    (sz : 2 < S.card) (hp : p ∈ S) (hq : q ∈ S) :
    angleAt (stalled A) (midpoint ℝ p q) =
      ∑ i ∈ S, if p ∈ S.erase i ∧ q ∈ S.erase i then
        angleAt (stalled (replaceAt A i c)) (midpoint ℝ p q) else 0 := by
  apply tendsto_nhds_unique (aperture_limit
    (stalled_contracts (midpoint_base (sub hp) (sub hq))))
  have apertures (a : ℝ) :
      aperture (stalled A) (midpoint ℝ p q) a =
      ∑ i ∈ S, aperture (stalled (replaceAt A i c)) (midpoint ℝ p q) a := by
    simp only [aperture,← sum_div,children_window fr sub ctr measurableSet_closedBall]
  simp_rw [apertures]
  apply tendsto_finsetSum
  intro i hi
  split
  · next h =>
    exact aperture_limit (stalled_contracts (midpoint_base (keep sub h.1) (keep sub h.2)))
  · next h =>
    apply missing_angle fr sub ctr sz hp hq hi
    by_contra! n
    exact h ⟨mem_erase.mpr ⟨n.1.symm,hp⟩,mem_erase.mpr ⟨n.2.symm,hq⟩⟩

end D4.Cell.Flag.Split
