-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.WordBernWeights

@[expose] public section

/-! Exact evaluation of a signed Bernstein cube at three affine
coordinates. No assumption on the proposed digits is needed. -/
noncomputable section
namespace D4.Credit.Triple.Bridge
open D4.BernBlock D4.Six.Box
set_option maxHeartbeats 1200000

variable {w d a q r : ℕ} {x y z t u v : ℝ} {I J K : Edge}

lemma cut_lane (a n q i : ℕ) {j : ℕ} (hj : j < n) :
    atLane a (cut a n q i) j = atLane a q (n*i+j) := by
  have c : cut a n q i = lane (width a*n) q i := by
    change (q >>> (width a*n*i)) % (1 <<< (width a*n)) = _
    rw [lane,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.one_mul]
  simp only [atLane,digit_mod,lane_group (width a) q n i j hj,c]

lemma coeff_ok (a q i : ℕ) : Good w x y z (coeff a q i) (atLane a q i) := by
  have e := (one_ok (w:=w) (x:=x) (y:=y) (z:=z) (BernBlock.digit a q i)).add (one_ok (2^a)).neg
  change Good w x y z ((one ((q >>> (width a*i)) % (1 <<< (a+1)))).plusCode
    (one (1 <<< a)).negCode) _
  simp only [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.one_mul,atLane,BernBlock.digit,sub_eq_add_neg]
  simpa only [BernBlock.digit,Nat.cast_pow,Nat.cast_ofNat] using e

lemma reverse_total (a q : ℕ) (t u v : ℝ) :
    total a q .x t u v =
      bern v 16 (fun k => bern u 16 (fun j => bern t 16
        (fun i => atLane a q (i+17*j+289*k)))) := by
  rw [total,commute t 16 u 16]
  simp_rw [commute t 16 v 16]
  rw [commute u 16 v 16]
  rfl

theorem bridge (hd : 0 < d) (hx : Hit (I.span d) x t) (hy : Hit (J.span d) y u)
    (hz : Hit (K.span d) z v) :
    Good w x y z (packed w a q d I J K)
      (((I.len * J.len * K.len : ℤ) : ℝ)^16 * total a q .x t u v) := by
  have fx : Hit (I.span d) (Degree.value x y z ⟨1,0,0⟩) t := by simpa [Degree.value] using hx
  have fy : Hit (J.span d) (Degree.value x y z ⟨0,1,0⟩) u := by simpa [Degree.value] using hy
  have fz : Hit (K.span d) (Degree.value x y z ⟨0,0,1⟩) v := by simpa [Degree.value] using hz
  rw [reverse_total,Int.cast_mul,Int.cast_mul,mul_pow,mul_pow,
    show (I.len:ℝ)^16 * J.len^16 * K.len^16 =
      (K.len:ℝ)^16 * (J.len^16 * (I.len^16 * 1)) by ring]
  refine fold_bern hd _ fz fun k hk => ?_
  refine fold_bern hd _ fy fun j hj => ?_
  refine fold_bern hd _ fx fun i hi => ?_
  rw [one_mul]
  have e := coeff_ok (w:=w) (x:=x) (y:=y) (z:=z)
    a (cut a 17 (cut a 289 q k) j) i
  rw [cut_lane _ _ _ _ hi,cut_lane _ _ _ _ (by omega : 17*j+i < 289),
    show 289*k + (17*j+i) = i+17*j+289*k by omega] at e
  exact e

theorem sound {p : Q} {s : ℝ} (h : p.Valid w x y z s)
    (hd : 0 < d) (hx : Hit (I.span d) x t) (hy : Hit (J.span d) y u)
    (hz : Hit (K.span d) z v)
    (ok : verify w a q d I J K p.a p.d r = true) :
    s = total a q .x t u v / r := by
  simp only [verify,Bool.and_eq_true,Nat.blt_eq] at ok
  have hpos : 0 < r * scale I J K := ok.1
  have hr : 0 < r := Nat.pos_of_mul_pos_right hpos
  have hs : 0 < scale I J K := Nat.pos_of_mul_pos_left hpos
  have he : 0 ≤ I.len*J.len*K.len := by
    by_contra! hn
    simp [scale, Int.toNat_of_nonpos hn.le] at hs
  have hs' : (scale I J K : ℝ) = ((I.len*J.len*K.len : ℤ):ℝ)^16 := by
    change (((I.len*J.len*K.len).toNat^16 : ℕ):ℝ) = _
    rw [Nat.cast_pow,← Int.cast_natCast,Int.toNat_of_nonneg he]
  refine h.unique (r:=⟨packed w a q d I J K,r * scale I J K⟩) ⟨hpos,?_⟩ ok.2
  change Good w x y z _ (((r * scale I J K : ℕ):ℝ) * (total a q .x t u v / r))
  rw [Nat.cast_mul,mul_comm (r:ℝ),mul_assoc,mul_div_cancel₀ _ (by positivity : (r:ℝ) ≠ 0),hs']
  exact bridge hd hx hy hz

theorem nonneg {p : Q} {s : ℝ} (h : p.Valid w x y z s)
    (hd : 0 < d) (hx : Hit (I.span d) x t) (hy : Hit (J.span d) y u)
    (hz : Hit (K.span d) z v)
    (ok : verify w a q d I J K p.a p.d r = true)
    (pos : 0 ≤ total a q .x t u v) : 0 ≤ s := by
  rw [sound h hd hx hy hz ok]
  exact div_nonneg pos (Nat.cast_nonneg _)

end D4.Credit.Triple.Bridge
