-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.RegularGram

@[expose] public section

/-! The unordered angular sums on the contact tetrahedron.
Paper: the regular contact case, `cells:contact`. -/
noncomputable section
namespace D4.Cell.Contact
open Real SphereGram Gram
open scoped Classical

theorem pair (K : Finset J) (h : K.card = 2) :
    twoAngle B K = π/3 + (if none ∉ K then π/6 else 0) := by
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp h
  cases i with
  | none =>
    cases j with
    | none => exact (ne rfl).elim
    | some j => simp [twoAngle,ns_angle,sn_angle]
  | some i =>
    cases j with
    | none => simp [twoAngle,ns_angle,sn_angle]
    | some j =>
      have n : i ≠ j := fun h => ne (congrArg some h)
      simp [twoAngle,n,n.symm,ss_angle]
      ring

theorem angle_sum (T : Finset J) (m : none ∈ T) :
    theta B T = (T.card.choose 2 : ℝ) * (π/3) + ((T.card - 1).choose 2 : ℝ) * (π/6) := by
  have f : (T.powersetCard 2).filter (fun K => none ∉ K) = (T.erase none).powersetCard 2 := by
    ext K
    simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_erase]
    exact and_right_comm
  apply Eq.trans (b := ∑ K ∈ T.powersetCard 2, (π/3 + if none ∉ K then π/6 else 0))
  · exact Finset.sum_congr rfl fun K h => pair K (Finset.mem_powersetCard.mp h).2
  rw [Finset.sum_add_distrib,← Finset.sum_filter,f,Finset.sum_const,Finset.sum_const,
    Finset.card_powersetCard,Finset.card_powersetCard,Finset.card_erase_of_mem m,
    nsmul_eq_mul,nsmul_eq_mul]

theorem total : theta B Finset.univ = 13*π/3 := by
  rw [angle_sum _ (Finset.mem_univ none)]
  norm_num [J,I,Nat.choose]
  ring

theorem incident (d : Finset I) (h : d.card = 2) :
    theta B (Finset.univ \ d.image some) = 7*π/6 := by
  have m : none ∈ (Finset.univ \ d.image some) := by simp
  have c : (Finset.univ \ d.image some).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective d (Option.some_injective _),h]
    norm_num [I]
  rw [angle_sum _ m,c]
  norm_num [Nat.choose]
  ring

theorem unit_cost (d : Finset I) (h : d.card = 2) : cost D d = 1 := by
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp h
  norm_num [cost,D,Layout.matrix,ne,ne.symm,sqrt4,Physical.weight_contact]

theorem credit (d : Finset I) (h : d.card = 2) : edgeCredit D B some d = π/6 := by
  have same : (fun i j : J => Classical.propDecidable (i = j)) =
      (inferInstance : DecidableEq J) := Subsingleton.elim _ _
  rw [edgeCredit,same,unit_cost d h,incident d h]
  ring

theorem sum_credit : (∑ d ∈ Finset.univ.powersetCard 2, edgeCredit D B some d) = π := by
  apply Eq.trans (b := ∑ _d ∈ (Finset.univ : Finset I).powersetCard 2, π/6)
  · exact Finset.sum_congr rfl fun d h => credit d (Finset.mem_powersetCard.mp h).2
  rw [Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul]
  norm_num [I,Nat.choose]
  ring

theorem angular_eq : angular D B some = -(11/12) := by
  rw [angular,total,sum_credit]
  field_simp [pi_ne_zero]
  ring

end D4.Cell.Contact
