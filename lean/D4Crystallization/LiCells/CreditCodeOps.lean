-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CreditCodeSound

@[expose] public section

/-! Arithmetic on trivariate radix codes. Every operation has a
polynomial witness. Only `Good.unique` needs the no-carry hypotheses. -/
noncomputable section
namespace D4.Credit.Triple

lemma Degree.key_add (a b : Degree) : (a.add b).key = a.key + b.key := by
  change (a.x + b.x) + 17 * ((a.y + b.y) + 17 * (a.z + b.z)) =
    a.x + 17 * (a.y + 17 * a.z) + (b.x + 17 * (b.y + 17 * b.z))
  ring

lemma Degree.value_add (a b : Degree) (x y z : ℝ) :
    Degree.value x y z (a.add b) = Degree.value x y z a * Degree.value x y z b := by
  change x^(a.x+b.x)*y^(a.y+b.y)*z^(a.z+b.z) = _
  rw [pow_add,pow_add,pow_add]
  unfold Degree.value
  ring

lemma read_append {R : Type} [Ring R] (p q : Terms) (f : Degree → R) :
    read (p ++ q) f = read p f + read q f := by simp [read]

def product (p q : Terms) : Terms :=
  p.flatMap fun a => q.map fun b => (a.1.add b.1, a.2*b.2)

lemma read_product {R : Type} [CommRing R] (p q : Terms) (f : Degree → R)
    (h : ∀ a b, f (a.add b) = f a * f b) :
    read (product p q) f = read p f * read q f := by
  induction p with
  | nil => simp [product,read]
  | cons t p ih =>
    have split : product (t::p) q = q.map (fun b => (t.1.add b.1,t.2*b.2)) ++ product p q := rfl
    rw [split,read_append,ih]
    simp only [read,List.map_cons,List.sum_cons,add_mul,add_left_inj,List.map_map]
    clear ih split
    induction q with
    | nil => simp
    | cons u q iq =>
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,Int.cast_mul,h,mul_add]
      rw [iq]
      ring

lemma mass_product (p q : Terms) : mass (product p q) = mass p * mass q := by
  induction p with
  | nil => simp [product,mass]
  | cons t p ih =>
    have split : product (t::p) q = q.map (fun b => (t.1.add b.1,t.2*b.2)) ++ product p q := rfl
    have e : mass (q.map (fun b => (t.1.add b.1,t.2*b.2))) = t.2.natAbs * mass q := by
      simp [mass,List.map_map,Function.comp_def,Int.natAbs_mul,List.sum_map_mul_left]
    rw [split]
    unfold mass at *
    simp only [List.map_append,List.sum_append,e,ih,List.map_cons,List.sum_cons,add_mul]

lemma Code.diff_plus (a b : Code) : (a.plusCode b).diff = a.diff + b.diff := by
  change ((a.plus+b.plus:ℕ):ℤ) - ((a.minus+b.minus:ℕ):ℤ) =
    (a.plus:ℤ)-a.minus + ((b.plus:ℤ)-b.minus)
  push_cast
  ring

lemma Code.diff_times (a b : Code) : (a.times b).diff = a.diff * b.diff := by
  change ((a.plus*b.plus+a.minus*b.minus:ℕ):ℤ) - ((a.plus*b.minus+a.minus*b.plus:ℕ):ℤ) =
    ((a.plus:ℤ)-a.minus) * ((b.plus:ℤ)-b.minus)
  push_cast
  ring

lemma Code.diff_mono (w : ℕ) (d : Degree) (n : ℤ) :
    (Code.mono w d n).diff = n * ((2:ℤ)^w)^d.key := by
  cases n with
  | ofNat n =>
    change ((n <<< (w*d.key) : ℕ):ℤ) - 0 = (n:ℤ) * _
    rw [sub_zero,Nat.shiftLeft_eq,pow_mul]
    push_cast
    rfl
  | negSucc n =>
    change 0 - (((n+1) <<< (w*d.key) : ℕ):ℤ) = Int.negSucc n * _
    rw [Nat.shiftLeft_eq,pow_mul,Int.negSucc_eq]
    push_cast
    ring

namespace Good
variable {w : ℕ} {x y z r s : ℝ} {a b : Code}

theorem zero : Good w x y z Code.zero 0 := by
  refine ⟨[],by simp [sizeFits],le_rfl,?_,?_⟩ <;> simp [read,Code.zero,Code.diff] <;> rfl

theorem mono (d : Degree) (n : ℤ) :
    Good w x y z (Code.mono w d n) (n * Degree.value x y z d) := by
  refine ⟨[(d,n)],?_,?_,?_,?_⟩
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    cases n <;> exact ⟨le_rfl,le_rfl,le_rfl⟩
  · cases n <;> simp [mass,Code.mono,Code.positive,Code.negative]
  · simp [read,Code.diff_mono]
  · simp [read]

theorem const (n : ℤ) : Good w x y z (Code.mono w ⟨0,0,0⟩ n) (n:ℝ) := by
  simpa [Degree.value] using (mono (w:=w) (x:=x) (y:=y) (z:=z) ⟨0,0,0⟩ n)

theorem add (A : Good w x y z a r) (B : Good w x y z b s) :
    Good w x y z (a.plusCode b) (r+s) := by
  obtain ⟨p,u,m,h,rfl⟩ := A
  obtain ⟨q,v,n,k,rfl⟩ := B
  refine ⟨p ++ q,?_,?_,?_,read_append _ _ _⟩
  · intro t ht
    rcases List.mem_append.mp ht with l|l
    · obtain ⟨i,j,k⟩ := u _ l
      exact ⟨i.trans (le_max_left _ _),j.trans (le_max_left _ _),k.trans (le_max_left _ _)⟩
    · obtain ⟨i,j,k⟩ := v _ l
      exact ⟨i.trans (le_max_right _ _),j.trans (le_max_right _ _),k.trans (le_max_right _ _)⟩
  · change mass (p ++ q) ≤ a.size + b.size
    simpa [mass] using Nat.add_le_add m n
  · rw [read_append,Code.diff_plus,h,k]

theorem mul (A : Good w x y z a r) (B : Good w x y z b s) :
    Good w x y z (a.times b) (r*s) := by
  obtain ⟨p,u,m,h,rfl⟩ := A
  obtain ⟨q,v,n,k,rfl⟩ := B
  refine ⟨product p q,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨i,hi,hit⟩ := List.mem_flatMap.mp ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hit
    obtain ⟨i₁,i₂,i₃⟩ := u _ hi
    obtain ⟨j₁,j₂,j₃⟩ := v _ hj
    exact ⟨Nat.add_le_add i₁ j₁, Nat.add_le_add i₂ j₂, Nat.add_le_add i₃ j₃⟩
  · rw [mass_product]
    exact Nat.mul_le_mul m n
  · rw [read_product,Code.diff_times,h,k]
    exact fun a b => by rw [Degree.key_add,pow_add]
  · exact read_product _ _ _ fun a b => Degree.value_add a b x y z

theorem neg (A : Good w x y z a r) : Good w x y z a.negCode (-r) := by
  obtain ⟨p,u,m,h,rfl⟩ := A
  let q : Terms := p.map fun t => (t.1,-t.2)
  have flip {R : Type} [Ring R] (f : Degree → R) : read q f = - read p f := by
    clear u m h
    unfold q
    induction p with
    | nil => simp [read]
    | cons t p ih =>
      simp only [read,List.map_cons,List.sum_cons,Int.cast_neg,neg_mul,neg_add] at ih ⊢
      rw [ih]
  refine ⟨q,?_,?_,?_,flip _⟩
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact u i hi
  · change mass q ≤ a.size
    simpa [q,mass,List.map_map,Function.comp_def] using m
  · rw [flip,h]
    change -((a.plus:ℤ)-a.minus) = (a.minus:ℤ)-a.plus
    ring

end Good
end D4.Credit.Triple
