-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.Dispersion

@[expose] public section
/-! Neighbours whose angular cap is exceeded. The only transverse inputs
    are the projection formula and nonnegative harmonic sums in dimension
    three. This uses the larger of the two caps on both intervals. -/
noncomputable section
namespace D4
open Finset
variable {ι : Type*}
def maxCap : ℝ := 0.514846
def projCap : ℝ := 44141/125000

lemma fractionLemma {x y z : ℝ} (xl : 1/2 ≤ x) (xy : x ≤ y) (yu : y ≤ maxCap)
    (zl : 1/2 ≤ z) (zu : z ≤ maxCap) :
    (maxCap-y*z)^2*(1-x^2) ≤ (maxCap-x*z)^2*(1-y^2) := by
  have m : 0 ≤ maxCap := by norm_num [maxCap]
  have q : maxCap^2 < 1/2 := by norm_num [maxCap]
  have xy' := xy.trans yu
  have y0 : 0 ≤ y := by linarith
  have x0 : 0 ≤ x := by linarith
  have z0 : 0 ≤ z := by linarith
  have s (w : ℝ) (p : 0 ≤ w) (r : w ≤ maxCap) : 0 ≤ z-maxCap*w ∧ 0 ≤ maxCap-z*w := by
    unfold maxCap at *
    have e := mul_le_mul zu r p m
    constructor <;> linarith
  obtain ⟨a,b⟩ := s x x0 xy'
  obtain ⟨d,e⟩ := s y y0 yu
  linarith only [mul_nonneg (sub_nonneg.mpr xy)
    (add_nonneg (mul_nonneg a e) (mul_nonneg b d))]

lemma projectedCap {x y h z : ℝ} (xl : 1/2 ≤ x) (xu : x ≤ maxCap)
    (yl : 1/2 ≤ y) (yu : y ≤ maxCap) (hp : 0 < h)
    (hn : h^2 = (1-x^2)*(1-y^2)) (pr : h*z ≤ maxCap - x*y) :
    z ≤ projCap := by
  have m : 0 ≤ maxCap := by norm_num [maxCap]
  have xu' : 0 ≤ 1-x^2 := by unfold maxCap at *; nlinarith
  have yu' : 0 ≤ 1-y^2 := by unfold maxCap at *; nlinarith
  have s := fractionLemma (le_refl (1/2)) xl xu yl yu
  have t := fractionLemma (le_refl (1/2)) yl yu (le_refl (1/2)) (xl.trans xu)
  have w : (maxCap-x*y)^2 ≤ (h*projCap)^2 := by
    rw [mul_pow, hn]
    have v := mul_le_mul_of_nonneg_right t xu'
    unfold maxCap projCap at *
    linarith only [s,v]
  have nb : 0 ≤ maxCap-x*y := by
    have := mul_le_mul xu yu (by linarith) m
    unfold maxCap at *
    linarith
  have top := (sq_le_sq₀ nb (mul_nonneg hp.le (by norm_num [projCap]))).mp w
  exact le_of_mul_le_mul_left (pr.trans top) hp

def p₂ (x : ℝ) := (3*x^2-1)/2
def p₃ (x : ℝ) := (5*x^3-3*x)/2
def p₄ (x : ℝ) := (35*x^4-30*x^2+3)/8
def poly (x : ℝ) := (x-projCap)*(x+1)*(x+3/5)^2
def harm (P : Finset ι) (s : ι → ι → ℝ) (p : ℝ → ℝ) :=
  ∑ i ∈ P, ∑ j ∈ P, p (s i j)

lemma polyExpand (x : ℝ) :
    poly x = 1565219/4687500 + (1433193/1562500)*x + (7176143/6562500)*p₂ x +
      (230859/312500)*p₃ x + (8/35)*p₄ x := by
  unfold poly projCap p₂ p₃ p₄
  ring

lemma harmonicLB {P : Finset ι} {s : ι → ι → ℝ}
    (a : 0 ≤ harm P s id) (b : 0 ≤ harm P s p₂)
    (c : 0 ≤ harm P s p₃) (d : 0 ≤ harm P s p₄) :
    (1565219/4687500:ℝ)*P.card^2 ≤ harm P s poly := by
  have eq : harm P s poly = 1565219/4687500*(P.card:ℝ)^2 +
      (1433193/1562500)*harm P s id + (7176143/6562500)*harm P s p₂ +
      (230859/312500)*harm P s p₃ + (8/35)*harm P s p₄ := by
    unfold harm
    simp only [polyExpand, id_eq, sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
    ring
  linarith

variable [DecidableEq ι]
lemma harmonicUB (P : Finset ι) (s : ι → ι → ℝ)
    (diag : ∀ i ∈ P, s i i = 1)
    (off : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → -1 ≤ s i j ∧ s i j ≤ projCap) :
    harm P s poly ≤ P.card * (1293744/390625) := by
  have k : P.card * (1293744/390625:ℝ) = ∑ _i ∈ P, poly 1 := by
    rw [sum_const,nsmul_eq_mul]
    norm_num [poly,projCap]
  rw [k]
  apply sum_le_sum
  intro i hi
  rw [← sum_erase_add P _ hi, diag i hi]
  apply add_le_of_nonpos_left
  apply sum_nonpos
  intro j hj
  obtain ⟨ne,m⟩ := mem_erase.mp hj
  obtain ⟨lo,up⟩ := off i hi j m (Ne.symm ne)
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr up) (by linarith)) (sq_nonneg _)

def near (P : Finset ι) (t : ι → ι → ℝ) (i : ι) : Finset ι :=
  P.filter fun j => i ≠ j ∧ 1/2 < t i j

/-- Data supplied by unit projections and the degree-one through degree-four
    Legendre addition formulas on the transverse sphere. -/
def Transverse (P : Finset ι) (t : ι → ι → ℝ) : Prop :=
  ∀ i ∈ P, ∃ s : ι → ι → ℝ,
    (∀ j ∈ near P t i, s j j = 1) ∧
    (∀ j ∈ near P t i, ∀ k ∈ near P t i, j ≠ k → -1 ≤ s j k ∧
      ∃ h : ℝ, 0 < h ∧ h^2 = (1-(t i j)^2)*(1-(t i k)^2) ∧
        h*s j k = t j k-t i j*t i k) ∧
    0 ≤ harm (near P t i) s id ∧ 0 ≤ harm (near P t i) s p₂ ∧
    0 ≤ harm (near P t i) s p₃ ∧ 0 ≤ harm (near P t i) s p₄

theorem nine {P : Finset ι} {t : ι → ι → ℝ} (proj : Transverse P t)
    (cap : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → t i j ≤ maxCap)
    (i : ι) (hi : i ∈ P) : (near P t i).card ≤ 9 := by
  obtain ⟨s,diag,off,h₁,h₂,h₃,h₄⟩ := proj i hi
  have low := harmonicLB h₁ h₂ h₃ h₄
  have high := harmonicUB _ s diag (by
    intro j hj k hk ne
    obtain ⟨mj,nj,lj⟩ := mem_filter.mp hj
    obtain ⟨mk,nk,lk⟩ := mem_filter.mp hk
    obtain ⟨z,w,wp,wn,we⟩ := off j hj k hk ne
    refine ⟨z, projectedCap lj.le (cap i hi j mj nj) lk.le (cap i hi k mk nk)
      wp wn ?_⟩
    rw [we]
    linarith only [cap j mj k mk ne])
  by_contra! bad
  have x : (10:ℝ) ≤ (near P t i).card := by exact_mod_cast Nat.succ_le_of_lt bad
  nlinarith only [x,low,high]

end D4
