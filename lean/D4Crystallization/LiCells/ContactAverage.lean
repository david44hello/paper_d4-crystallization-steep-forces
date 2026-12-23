-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ContactKernel
public import D4Crystallization.LiCells.PolyUniSigns

@[expose] public section

/-! Integrating the checked eighth degree polynomial term by term.
The uniform discrepancy 1 / 25000 is multiplied by the moment 1 / 5.
Paper: the Lipschitz bound for the vertex integral, `cells:lipschitz`.
-/
noncomputable section
namespace D4.Cell.Flag.Contact
open MeasureTheory Real Set Finset

lemma B8_bounds (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) :
    0 ≤ value Poly.B8 x ∧ value Poly.B8 x ≤ 2/(1+x)^3 ∧
      2/(1+x)^3 ≤ value Poly.B8 x + 1/25000 := by
  have p := Poly.nonnegB8pos x lo hi
  have a := Poly.nonnegB8 x lo hi
  have b := Poly.nonnegB8hi x lo hi
  have c : Form.val x 0 0 (Form.frac 1 25000) = 1/25000 := by
    rw [Form.val_frac _ (by decide)]
    norm_num
  simp only [Poly.testB8pos,Poly.testB8,Poly.testB8hi,Form.val_sub,Form.val_mul,Form.val_add,
    Form.val_pow,Form.val_x,Poly.val_one,Poly.val_two,Poly.val_series,c] at p a b
  have t : 0 < (1+x)^3 := by positivity
  exact ⟨p,(le_div_iff₀' t).mpr (sub_nonneg.mp a),(div_le_iff₀' t).mpr (sub_nonneg.mp b)⟩

def approx (q z : ℝ) := z^4 * value Poly.B8 (q*z^2)

lemma approx_cont (q : ℝ) : Continuous (approx q) := by
  unfold approx value
  fun_prop

lemma approx_value (q : ℝ) : (∫ z in (0:ℝ)..1, approx q z) = bound8 q := by
  let f (i : ℕ) (z : ℝ) := (coefR Poly.B8 i * q^i) * z^(2*i+4)
  have e (z : ℝ) : approx q z = ∑ i ∈ range Poly.B8.length, f i z := by
    rw [approx,value,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_pow,← pow_mul]
    unfold f
    rw [pow_add]
    ring
  have h (i) (_ : i ∈ range Poly.B8.length) : IntervalIntegrable (f i) volume 0 1 :=
    (by unfold f; fun_prop : Continuous (f i)).intervalIntegrable _ _
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum h,bound8]
  refine sum_congr rfl fun i _ => ?_
  unfold f
  rw [intervalIntegral.integral_const_mul,integral_pow,one_pow,
    zero_pow (Nat.succ_ne_zero _),sub_zero]
  push_cast
  ring

lemma approx_error : (∫ z in (0:ℝ)..1, z^4*(1/25000:ℝ)) = 1/125000 := by
  rw [intervalIntegral.integral_mul_const,integral_pow]
  norm_num

lemma rate_bounds (q : ℝ) (lo : 0 < q) (hi : q ≤ 1) :
    0 ≤ bound8 q ∧ bound8 q ≤ rateAvg q ∧ rateAvg q ≤ bound8 q + 1/125000 := by
  have h (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ approx q z ∧ approx q z ≤ rate q z ∧
      rate q z ≤ approx q z + z^4*(1/25000) := by
    have u : q*z^2 ≤ 1 := mul_le_one₀ hi (by positivity) (pow_le_one₀ hz.1 hz.2)
    obtain ⟨p,a,b⟩ := B8_bounds (q*z^2) (by positivity) u
    have n : 0 ≤ z^4 := by positivity
    rw [approx,rate,← mul_add]
    exact ⟨mul_nonneg n p,mul_le_mul_of_nonneg_left a n,mul_le_mul_of_nonneg_left b n⟩
  have ia : IntervalIntegrable (approx q) volume 0 1 := (approx_cont q).intervalIntegrable _ _
  have ir : IntervalIntegrable (rate q) volume 0 1 := (rate_cont lo).intervalIntegrable _ _
  have it : IntervalIntegrable (fun z : ℝ => z^4*(1/25000:ℝ)) volume 0 1 :=
    (by fun_prop : Continuous (fun z : ℝ => z^4*(1/25000:ℝ))).intervalIntegrable _ _
  rw [← approx_value,rateAvg,← approx_error,← intervalIntegral.integral_add ia it]
  exact ⟨intervalIntegral.integral_nonneg zero_le_one (fun z hz => (h z hz).1),
    intervalIntegral.integral_mono_on zero_le_one ia ir (fun z hz => (h z hz).2.1),
    intervalIntegral.integral_mono_on zero_le_one ir (ia.add it) (fun z hz => (h z hz).2.2)⟩

end D4.Cell.Flag.Contact
