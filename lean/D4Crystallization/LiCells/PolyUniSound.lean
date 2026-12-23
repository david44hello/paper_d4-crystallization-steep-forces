-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PolyUni
public import D4Crystallization.LiCells.PolyExprSound

@[expose] public section

/-! Soundness of the univariate Bernstein checker. It is a one-dimensional
variant of CreditCodeSound with a single unrestricted axis. Only the total
number of slots limits its degree.
Paper: the sign checks of `cells:checks`.
-/
noncomputable section
namespace D4.Cell.Flag.Uni
open D4.Credit.Triple Form
open Finset hiding val
set_option maxHeartbeats 750000
variable {w : ℕ} {a b c u v : ℝ} {p r : Code} {P R : Q}

theorem thin_key {t : Terms} (h : sizeFits t p) (hp : thin p = true) :
    ∀ i ∈ t, i.1.key < 4913 ∧ Degree.value a b c i.1 = a ^ i.1.key := by
  intro i hi
  have le := h i hi
  simp only [Degree.le] at le
  simp only [thin,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at hp
  have y0 : i.1.y = 0 := by omega
  have z0 : i.1.z = 0 := by omega
  simp [Degree.key,Degree.value,y0,z0]
  omega

theorem thin_sum {t : Terms} (h : sizeFits t p) (hp : thin p = true) :
    read t (Degree.value a b c) = ∑ j ∈ range 4913, (digit t j : ℝ) * a^j := by
  have e := thin_key (a:=a) (b:=b) (c:=c) h hp
  rw [← read_key (fun j => a^j) t (fun i hi => (e i hi).1)]
  unfold D4.Credit.Triple.read
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [(e i hi).2]

theorem good_eq (A : Good w a b c p u) (B : Good w a b c r v)
    (h : matchCode w p r = true) : u = v := by
  simp only [matchCode,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨hp,hr⟩,small⟩,eq⟩ := h
  obtain ⟨t,dt,mt,et,rfl⟩ := A
  obtain ⟨s,ds,ms,es,rfl⟩ := B
  have same : p.diff = r.diff := by
    change (p.plus:ℤ)-p.minus = (r.plus:ℤ)-r.minus
    change p.plus + r.minus = r.plus + p.minus at eq
    omega
  have tp := thin_key (a:=a) (b:=b) (c:=c) dt hp
  have sr := thin_key (a:=a) (b:=b) (c:=c) ds hr
  rw [read_key (fun j => ((2:ℤ)^w)^j) t (fun i hi => (tp i hi).1)] at et
  rw [read_key (fun j => ((2:ℤ)^w)^j) s (fun i hi => (sr i hi).1)] at es
  have tiny : ∀ i, (digit t i - digit s i).natAbs < ((2:ℤ)^w).natAbs := by
    intro i
    apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
    apply lt_of_le_of_lt (Nat.add_le_add ((digit_bound t i).trans mt) ((digit_bound s i).trans ms))
    simpa [Int.natAbs_pow,Nat.shiftLeft_eq] using small
  simp only [Int.cast_id] at et es
  have E := radix_unique ((2:ℤ)^w) (pow_pos (by decide) _) 4913
    (fun i => digit t i - digit s i) (fun i _ => tiny i)
    (by simp only [sub_mul,sum_sub_distrib,et,es,same,sub_self])
  rw [thin_sum dt hp,thin_sum ds hr]
  refine sum_congr rfl fun j hj => ?_
  rw [sub_eq_zero.mp (E j (mem_range.mp hj))]

theorem rat_eq (A : P.Valid w a b c u) (B : R.Valid w a b c v)
    (ok : matchQ w P R = true) : u = v := by
  have e := good_eq (A.same_den (Nat.dvd_lcm_left _ _)) (B.same_den (Nat.dvd_lcm_right _ _)) ok
  exact mul_left_cancel₀ (by exact_mod_cast (Nat.lcm_pos A.1 B.1).ne') e

theorem series_pos {l r : Form} (hl : 0 ≤ val a b c l) (hr : 0 ≤ val a b c r)
    (co : List ℕ) : 0 ≤ val a b c (series l r co) := by
  induction co with
  | nil => simpa [series] using (val_nat (a:=a) (b:=b) (c:=c) 0).symm.le
  | cons k ks ih =>
    rw [series,val_add,val_mul,val_pow,val_mul,val]
    exact add_nonneg (mul_nonneg (by positivity) (pow_nonneg hl _)) (mul_nonneg hr ih)

theorem Piece.nonneg {piece : Piece} {f : Form} (h : piece.ok f w = true)
    (ha : (piece.lo:ℝ) ≤ piece.scale * a) (hb : (piece.scale:ℝ) * a ≤ piece.hi) :
    0 ≤ val a b c f := by
  simp only [Piece.ok,Bool.and_eq_true] at h
  rw [rat_eq (valid w f) (valid w piece.poly) h.2,Piece.poly,val_mul,val]
  refine mul_nonneg (by positivity) (series_pos ?_ ?_ _)
  · simp only [val_sub,val]
    simpa using sub_nonneg.mpr hb
  · simp only [val_sub,val]
    simpa using sub_nonneg.mpr ha

end D4.Cell.Flag.Uni
