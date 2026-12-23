-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerCap

@[expose] public section

/-!
The two-dimensional disc sections of a three-site wedge at one endpoint
and at the midpoint of the same edge. No spherical-coordinate Jacobian is used.
Paper: the ball sections of the lower cells, `cells:sections` (`cells:cap`, `cells:disc`).
-/
noncomputable section
namespace D4.Lower
open Real intervalIntegral Set

def diskArea (b s p : ℝ) : ℝ :=
  π * min ((p/b)^2 - p^2) (1-s^2-p^2)

theorem diskPolynomial (a c l h : ℝ) :
    (∫ u in l..h, π*(a+c*u^2)) =
      π*(a*h+c*h^3/3 - (a*l+c*l^3/3)) := by
  have d : ∀ t : ℝ, HasDerivAt (fun u => a*u+c*u^3/3) (a+c*t^2) t := by
    intro t
    convert ((hasDerivAt_id' t).const_mul a).add
      ((((hasDerivAt_id' t).pow 3).const_mul c).div_const 3) using 1 <;> try rfl
    ring
  rw [integral_const_mul, integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((by fun_prop : Continuous (fun u : ℝ => a+c*u^2)).intervalIntegrable _ _)]

theorem diskSlice {b s p : ℝ} (hb : 0 < b) (hs : 0 ≤ s) (hs' : s ≤ 1) (hp : 0 ≤ p) :
    (∫ u in (0:ℝ)..p, diskArea b s u) =
      π*(primitive s p - b*primitive s (min (p/b) (rib s))) := by
  have r0 : 0 ≤ rib s := sqrt_nonneg _
  let t := b * min (p/b) (rib s)
  have t0 : 0 ≤ t := mul_nonneg hb.le (le_min (div_nonneg hp hb.le) r0)
  have tm : t = min p (b*rib s) := by
    unfold t
    rw [mul_min_of_nonneg _ _ hb.le, mul_div_cancel₀ _ hb.ne']
  have tp : t ≤ p := tm.trans_le (min_le_left _ _)
  have tr : t ≤ b*rib s := tm.trans_le (min_le_right _ _)
  have cont : Continuous (diskArea b s) := by unfold diskArea; fun_prop
  have lo : (∫ u in (0:ℝ)..t, diskArea b s u) =
      ∫ u in (0:ℝ)..t, π*(0+(1/b^2-1)*u^2) := by
    apply integral_congr
    rw [uIcc_of_le t0]
    intro u hu
    have ur : u/b ≤ rib s := (div_le_iff₀ hb).mpr ((hu.2.trans tr).trans_eq (mul_comm _ _))
    have uu := pow_le_pow_left₀ (div_nonneg hu.1 hb.le) ur 2
    rw [ribSq hs hs'] at uu
    rw [diskArea, min_eq_left (sub_le_sub uu le_rfl)]
    ring
  have hi : (∫ u in t..p, diskArea b s u) =
      ∫ u in t..p, π*((1-s^2)+(-1)*u^2) := by
    apply integral_congr_Ioo_of_le tp
    intro u hu
    have ur : b*rib s < u := by
      have q := hu.1
      rw [tm, min_lt_iff] at q
      exact q.resolve_left (not_lt.mpr hu.2.le)
    have uu := pow_le_pow_left₀ r0 ((le_div_iff₀ hb).mpr
      ((mul_comm _ _).trans_le ur.le)) 2
    rw [ribSq hs hs'] at uu
    rw [diskArea, min_eq_right (sub_le_sub uu le_rfl)]
    ring
  rw [← integral_add_adjacent_intervals (cont.intervalIntegrable 0 t)
    (cont.intervalIntegrable t p), lo, hi, diskPolynomial, diskPolynomial]
  unfold primitive t
  field_simp
  ring

theorem capMin {b k s : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    min (cap k s / b) (rib s) = cap (k/b) s := by
  have r0 : 0 ≤ rib s := sqrt_nonneg _
  have r : rib s ≤ rib s / b := (le_div_iff₀ hb).mpr
    (mul_le_of_le_one_right r0 hb')
  unfold cap
  rw [show min (k*s) (rib s) / b = min (k*s/b) (rib s / b) by
    simp only [div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr hb.le)],
    min_assoc, min_eq_right r, div_mul_eq_mul_div]

theorem wedgeCap {b k : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hk : 0 ≤ k) :
    (∫ s in (0:ℝ)..1, ∫ p in (0:ℝ)..cap k s, diskArea b s p) =
      π/4*(arctan k - b*arctan (k/b)) := by
  have eq : (∫ s in (0:ℝ)..1, ∫ p in (0:ℝ)..cap k s, diskArea b s p) =
      ∫ s in (0:ℝ)..1, π*(primitive s (cap k s) - b*primitive s (cap (k/b) s)) := by
    apply integral_congr
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have lo : 0 ≤ cap k s := le_min (mul_nonneg hk hs.1) (sqrt_nonneg _)
    dsimp only
    rw [diskSlice hb hs.1 hs.2 lo, capMin hb hb']
  rw [eq, integral_const_mul, integral_sub, integral_const_mul, lineIntegral hk,
    lineIntegral (div_nonneg hk hb.le)]
  · ring
  · exact (show Continuous (fun s => primitive s (cap k s)) by
      unfold primitive cap rib; fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun s => b*primitive s (cap (k/b) s)) by
      unfold primitive cap rib; fun_prop).intervalIntegrable _ _

theorem wedgeLink {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    2 * (∫ s in (0:ℝ)..1, ∫ p in (0:ℝ)..rib s, diskArea b s p) =
      π^2/4*(1-b) := by
  have eq : (∫ s in (0:ℝ)..1, ∫ p in (0:ℝ)..rib s, diskArea b s p) =
      ∫ s in (0:ℝ)..1, (π*(1-b)*2/3)*(rib s)^3 := by
    apply integral_congr
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have rp : 0 ≤ rib s := sqrt_nonneg _
    have r : rib s ≤ rib s / b := (le_div_iff₀ hb).mpr (mul_le_of_le_one_right rp hb')
    dsimp only
    rw [diskSlice hb hs.1 hs.2 rp, min_eq_right r, primitive, ← ribSq hs.1 hs.2]
    ring
  rw [eq, integral_const_mul, hemiIntegral]
  ring

end D4.Lower
