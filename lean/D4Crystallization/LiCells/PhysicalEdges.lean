-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PhysicalStar
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Unordered positive edges for a finite packing

Use sets of two distinct sites. Filtering by the strictly positive weight
discards whole rim edges. The star identity is valid for every finite set,
without appealing to the distance lower bound. The finite case has no loops.
Paper: angle fractions and the finite volume bound, `prop:account`.
-/

noncomputable section
namespace D4
namespace Physical
open Finset
open scoped Classical
variable {s e : Finset E} {x y : E}

/-- Average the two ordered endpoint evaluations to avoid a chosen ordering. -/
def edgeWeight (e : Finset E) : ℝ :=
  (∑ v ∈ e, count e v) / 2

def edges (s : Finset E) := (s.powersetCard 2).filter fun e => 0 < edgeWeight e

def endpoint (v : E) (e : Finset E) : ℕ := if v ∈ e then 1 else 0

theorem edgeWeight_pair (h : x ≠ y) :
    edgeWeight {x,y} = weight (dist x y) := by
  have eraseY : ({x,y} : Finset E).erase y = {x} := by
    ext z
    simp only [mem_erase,mem_insert,mem_singleton]
    grind
  have eraseX : ({x,y} : Finset E).erase x = {y} := by
    ext z
    simp only [mem_erase,mem_insert,mem_singleton]
    grind
  rw [edgeWeight,sum_insert (by simpa using h),sum_singleton]
  simp only [count,eraseX,eraseY,sum_singleton,dist_comm y x]
  ring

theorem mem_edges : e ∈ edges s ↔ e ⊆ s ∧ e.card = 2 ∧ 0 < edgeWeight e := by
  simp only [edges, mem_filter, mem_powersetCard,and_assoc]

theorem posWeight (s : Finset E) : ∀ e ∈ edges s, 0 < edgeWeight e :=
  fun _ he => (mem_edges.mp he).2.2

theorem edge_parts (he : e ∈ edges s) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ e = {x,y} ∧ dist x y < R := by
  obtain ⟨h,c,p⟩ := mem_edges.mp he
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp c
  refine ⟨x,h (by simp),y,h (by simp),n,rfl,?_⟩
  rw [edgeWeight_pair n] at p
  exact lt_of_not_ge fun k => p.ne' (weight_zero k)

theorem pair_edge (hx : x ∈ s) (hy : y ∈ s) (h : x ≠ y) (d : dist x y < R) :
    ({x,y} : Finset E) ∈ edges s := by
  rw [mem_edges,edgeWeight_pair h]
  refine ⟨?_,card_eq_two.mpr ⟨x,y,h,rfl⟩,weight_pos d⟩
  intro z hz
  rcases mem_insert.mp hz with rfl|a
  · exact hx
  · exact (mem_singleton.mp a).symm ▸ hy

theorem multiplicity (s : Finset E) :
    ∀ e ∈ edges s, (∑ v ∈ s, (endpoint v e : ℝ)) = 2 := by
  intro e he
  obtain ⟨sub,c,_⟩ := mem_edges.mp he
  have eq : s.filter (fun v => v ∈ e) = e := filter_mem_eq_inter.trans (inter_eq_right.mpr sub)
  simp only [endpoint, Nat.cast_ite, Nat.cast_one,Nat.cast_zero, ← sum_filter,eq,
    sum_const,nsmul_eq_mul,c]
  norm_num

theorem edges_at (hx : x ∈ s) :
    (edges s).filter (fun e => x ∈ e) =
      (support s x).image (fun y => ({x,y} : Finset E)) := by
  ext z
  constructor
  · intro h
    obtain ⟨he,hx'⟩ := mem_filter.mp h
    obtain ⟨u,hu,v,hv,uv,rfl,d⟩ := edge_parts he
    rcases mem_insert.mp hx' with rfl|a
    · exact mem_image.mpr ⟨v,mem_support.mpr ⟨⟨uv.symm,hv⟩,by rwa [dist_comm]⟩,rfl⟩
    · obtain rfl := mem_singleton.mp a
      exact mem_image.mpr ⟨u,mem_support.mpr ⟨⟨uv,hu⟩,d⟩,pair_comm _ _⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨⟨n,m⟩,d⟩ := mem_support.mp hv
    exact mem_filter.mpr ⟨pair_edge hx m n.symm (by rwa [dist_comm]),by simp⟩

theorem stars (s : Finset E) :
    ∀ v ∈ s, count s v = ∑ e ∈ edges s, (endpoint v e : ℝ)*edgeWeight e := by
  intro v hv
  simp only [endpoint,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,
    ← sum_filter]
  rw [edges_at hv, sum_image, count_eq_mass]
  · apply sum_congr rfl
    intro y hy
    obtain ⟨⟨n,_⟩,d⟩ := mem_support.mp hy
    rw [edgeWeight_pair n.symm,dist_comm,weight,max_eq_right (sub_nonneg.mpr d.le)]
    rfl
  · intro y hy z _ e
    change ({v,y} : Finset E) = {v,z} at e
    have ymem : y ∈ ({v,z} : Finset E) := by rw [← e]; simp
    exact mem_singleton.mp ((mem_insert.mp ymem).resolve_left (mem_support.mp hy).1.1)

end Physical
end D4
