-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.BernRegion
public import D4Crystallization.LiCells.BernValue

@[expose] public section

/-! The packed checker certifies a nonnegative Bernstein polynomial on
the legal part of the closed cube. The Step and rotate rules also
allow a covering tree to be proved in bounded pieces. -/
namespace D4.BernBlock
open Six.Box

def Valid (w : ℕ) (a : Axis) (d : ℕ) (I J K : Edge) (q : ℕ) : Prop :=
  ∀ {x y z t u v : ℝ}, Legal x y z → Hit (I.span d) x t → Hit (J.span d) y u →
    Hit (K.span d) z v → 0 ≤ total w q a t u v

variable {w d q : ℕ} {a : Axis} {I J K : Edge}

theorem done (ok : good w q = true) : Valid w a d I J K q := by
  intro _ _ _ _ _ _ _ hx hy hz
  exact good_total ok hx.lower hx.upper hy.lower hy.upper hz.lower hz.upper

theorem outside_box (hd : 0 < d) (bad : discard d I J K = true) : Valid w a d I J K q := by
  intro _ _ _ _ _ _ g hx hy hz
  have t := discard_sound hd bad
  rw [g.inside hx.has hy.has hz.has] at t
  contradiction

theorem rotate (ok : Valid w a.next d J K I q) : Valid w a d I J K q := by
  intro _ _ _ _ _ _ g hx hy hz
  rw [cycle_total]
  exact ok g.rotate hy hz hx

theorem step (hd : 0 < d)
    (left : Valid w a.next (2*d) J.twice K.twice I.left (half w a.stride q false))
    (right : Valid w a.next (2*d) J.twice K.twice I.right (half w a.stride q true)) :
    Valid w a d I J K q := by
  intro x y z t u v g hx hy hz
  have hy' : Hit (J.twice.span (2*d)) y u := by rwa [Edge.span_twice _ hd]
  have hz' : Hit (K.twice.span (2*d)) z v := by rwa [Edge.span_twice _ hd]
  rcases le_total t (1/2) with l | r
  · have h : Hit (I.left.span (2*d)) x (2*t) := by
      rw [Edge.span_left _ hd]
      exact hx.left l
    have e := (left g.rotate hy' hz' h).trans
      (split_total a w q false h.lower h.upper hy.lower hy.upper hz.lower hz.upper)
    rwa [show parent false (2*t) = t by simp [parent]] at e
  · have h : Hit (I.right.span (2*d)) x (2*t-1) := by
      rw [Edge.span_right _ hd]
      exact hx.right r
    have e := (right g.rotate hy' hz' h).trans
      (split_total a w q true h.lower h.upper hy.lower hy.upper hz.lower hz.upper)
    rwa [show parent true (2*t-1) = t by simp [parent]] at e

theorem sound {fuel : ℕ} (hd : 0 < d) (ok : pass w fuel a d I J K q = true) :
    Valid w a d I J K q := by
  induction fuel generalizing a d I J K q with
  | zero =>
    rw [pass,Bool.or_eq_true] at ok
    rcases ok with h|h
    · exact done h
    · exact outside_box hd h
  | succ fuel ih =>
    rw [pass,Bool.or_eq_true,Bool.or_eq_true] at ok
    rcases ok with (h|h)|h
    · exact done h
    · exact outside_box hd h
    cases e : short I J K <;> rw [e] at h
    · rw [cond_false,Bool.and_eq_true] at h
      exact step hd (ih (by omega) h.1) (ih (by omega) h.2)
    · rw [cond_true] at h
      exact rotate (ih hd h)

end D4.BernBlock
