import MarkedConvex
import MarkedValidity

/-!
Flip the diagonal of a strictly convex pair. Only the combinatorial
incidence argument is shared with the collapsed case. All prices and
Steiner costs are compared at the actual coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane} {i j u v : V}

structure Cross (D : Complex V) (p : V → Plane) (i j u v : V) : Prop where
  disk : Polygon D
  first : tri i j u ∈ D
  second : tri i j v ∈ D
  convex : ConvexPair p i j u v

theorem Hinge.contacts {a s : Finset V} (h : Hinge a s v) (g : Polygon D)
    (sub : flap a s v ⊆ D) :
    Interface (D \ flap a s v) (flap a s v) (splitAt {a} s v) ∧
    Interface (D \ flap a s v) (splitAt {a} s v) (flap a s v) := by
  constructor
  · intro b hb t ht
    obtain ⟨i,hi,ib⟩ := not_subset.mp (h.context g sub hb).1
    refine ⟨_,split_makes (mem_singleton_self a) h.inc hi,?_⟩
    intro j hj
    have ha : j ∈ insert v a := h.support ▸ in_vertices ht (mem_inter.mp hj).2
    apply mem_insert.mpr
    exact (mem_insert.mp ha).imp_right fun k =>
      mem_erase.mpr ⟨fun e => ib (e ▸ (mem_inter.mp hj).1),k⟩
  · intro b hb t ht
    have ha : b ∩ t ⊆ insert v a := by
      rw [← h.support,h.keeps.same]
      exact inter_subset_right.trans (in_vertices ht)
    by_cases hv : v ∈ b
    · refine ⟨_,mem_lip,?_⟩
      intro j hj
      apply mem_insert.mpr
      exact (mem_insert.mp (ha hj)).imp_right ((h.context g sub hb).2 hv _ (mem_inter.mp hj).1)
    · refine ⟨_,mem_base,?_⟩
      intro j hj
      exact (mem_insert.mp (ha hj)).resolve_left (fun e => hv (e ▸ (mem_inter.mp hj).1))

namespace Cross

def midpoint (p : V → Plane) (i j v k : V) :=
  if k=v then line (p i) (p j) (1/2) else p k

/-- A reference patch with the given incidence pattern. -/
theorem layout (q : Cross D p i j u v) : Quad D (midpoint p i j v) i j u v (1/2) := by
  obtain ⟨_,_,iv,_,jv,uv⟩ := q.convex.ne
  exact ⟨q.disk,q.first,q.second,uv,⟨by norm_num,by norm_num⟩,by simp [midpoint,iv,jv]⟩

theorem new_patch (i j u v : V) :
    pairPatch u v j i = {tri i v u,tri v j u} := by
  have A : tri u v i = tri i v u := by ext;simp [tri];grind
  have B : tri u v j = tri v j u := (tri_shift _ _ _).symm
  rw [pairPatch,A,B]

theorem swap (q : Cross D p i j u v) :
    Swap (rest D i j u v) (pairPatch i j u v) (pairPatch u v j i) p := by
  have a := q.layout
  have k := a.hinge.keeps.same
  have g := a.hinge.contacts a.disk a.sub
  rw [Quad.pair_eq,a.split,← new_patch] at k g
  exact ⟨k,q.convex.region_eq.trans ((congrArg (hull p) k).trans
    q.convex.reverse.region_eq.symm),g.1,g.2⟩

theorem same (q : Cross D p i j u v) : SameDisk D (revised D i j u v) p := by
  let R := rest D i j u v
  have a := q.layout
  have sub : pairPatch i j u v ⊆ D := insert_subset q.second (singleton_subset_iff.mpr q.first)
  have eq : R ∪ pairPatch i j u v = D := sdiff_union_of_subset sub
  have d : Polygon (R ∪ pairPatch i j u v) := eq.symm ▸ q.disk
  have k := a.hinge.change a.disk a.sub
  rw [Quad.pair_eq,a.split,← new_patch] at k
  have pres : KeepsBoundary (R ∪ pairPatch i j u v) (R ∪ pairPatch u v j i) := by
    rw [eq];exact k.2
  have goal : SameDisk (R ∪ pairPatch i j u v) (R ∪ pairPatch u v j i) p := by
    refine ⟨k.1,pres,?_,?_,?_⟩
    · intro E _ f rail
      exact q.swap.wires d k.1 (q.convex.chord rail) (q.convex.reverse.chord rail)
    · intro E _ f rail
      exact q.swap.price d k.1 (q.convex.chord rail) (q.convex.reverse.chord rail)
    · exact q.swap.steiner d k.1 (q.convex.chord rail_id) (q.convex.reverse.chord rail_id)
  rw [eq,new_patch] at goal
  exact goal

end Cross
end Oct.Marked
