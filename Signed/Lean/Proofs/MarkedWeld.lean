import MarkedGlue
import MarkedFuseCost

/-!
Contraction at a zero boundary side identifies the two remaining sides
of its triangle. In a nonempty arm the interface edge is on the rim.
The two arms have no other common old vertex. Their oriented faces still
induce opposite edge directions when the two names are merged.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset

variable {V : Type*} [DecidableEq V] {D L R : Complex V} {a b : Finset V}
  {p : V → Plane} {i j v : V} {O : Finset V → Finset (V × V)}

theorem Cycle.no_loop (n : a.card=3) {T : Finset (V × V)} (h : Cycle p a T)
    {x y : V} (he : (x,y) ∈ T) : x≠y := by
  obtain ⟨a,b,c,t,rfl,_⟩ := h
  have ne := three_distinct n t
  simp only [arrows,mem_insert,mem_singleton,Prod.mk.injEq] at he
  grind

namespace Weld

theorem left_miss (h : Weld D p i j v L R) : j ∉ vertices L := by
  have no := h.fork.miss h.ne.2.2
  rw [h.fork.left.support] at no
  exact fun k => no (mem_union_right _ k)

theorem not_triangle (h : Weld D p i j v L R) (ha : a ∈ L) : a ≠ tri i j v := by
  intro e
  exact h.left_miss (in_vertices ha (by simp [e,tri]))

theorem injection (h : Weld D p i j v L R) :
    Set.InjOn (fuse i j) (↑(vertices R)) := fuse_inj h.swap.left_miss _

theorem meet (h : Weld D p i j v L R) {x y : V} (l : x ∈ vertices L) (r : y ∈ vertices R)
    (eq : fuse i j y=x) : (x=i ∧ y=j) ∨ (x=v ∧ y=v) := by
  by_cases he : y=j
  · exact Or.inl ⟨by simpa [fuse,he] using eq.symm,he⟩
  · have e : y=x := by simpa [fuse,he] using eq
    clear eq
    subst x
    have hv : y ∈ vertices (arm {i,v} L) ∩ vertices (arm {j,v} R) := by
      rw [h.fork.left.support,h.fork.right.support]
      exact mem_inter.mpr ⟨mem_union_right _ l,mem_union_right _ r⟩
    rw [h.fork.joint,mem_singleton] at hv
    exact Or.inr ⟨hv,hv⟩

theorem only_side (h : Weld D p i j v L R) :
    vertices L ∩ vertices (relabel R (fuse i j)) ⊆ ({i,v}:Finset V) := by
  rw [vertices_relabel]
  intro x hx
  obtain ⟨l,r⟩ := mem_inter.mp hx
  obtain ⟨y,hy,e⟩ := mem_image.mp r
  rcases h.meet l hy e with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp

theorem bank (h : Weld D p i j v L R) (ne : L≠∅) :
    Polygon L ∧ Rim L {i,v} := by
  obtain ⟨g,a,ha,k⟩ := h.fork.left.resolve_left ne
  refine ⟨g,a,ha,k,?_⟩
  intro b hb hit
  have sub : ({i,v} : Finset V) ⊆ tri i j v := by unfold tri;grind
  rcases h.disk.mesh.edge _ (by simp [h.ne.2.1]) _
      (h.fork.sub.1 hb) _ (h.fork.sub.1 ha) _ h.face hit k sub with e|e|e
  · exact e
  · exact (h.not_triangle hb e).elim
  · exact (h.not_triangle ha e).elim

theorem joined_disk (h : Weld D p i j v L R) (ne : L≠∅ ∨ R≠∅) :
    Polygon (L ∪ relabel R (fuse i j)) ∧
      ∃ a ∈ L ∪ relabel R (fuse i j), ({i,v} : Finset V) ⊆ a := by
  have Q (nr : R≠∅) : Polygon (relabel R (fuse i j)) ∧ Rim (relabel R (fuse i j)) {i,v} := by
    obtain ⟨g,r⟩ := h.swap.bank nr
    have k := r.relabel _ h.injection
    have eq : ({j,v} : Finset V).image (fuse i j) = {i,v} := by
      simp [fuse,h.ne.2.2.symm]
    rw [eq] at k
    exact ⟨g.relabel _ h.injection,k⟩
  by_cases nl : L=∅
  · obtain ⟨g,a,ha,k,_⟩ := Q (ne.resolve_left (not_not.mpr nl))
    rw [nl,empty_union]
    exact ⟨g,_,ha,k⟩
  obtain ⟨g,rl⟩ := h.bank nl
  have rcopy := rl
  obtain ⟨a,ha,k,_⟩ := rcopy
  refine ⟨?_,_,mem_union_left _ ha,k⟩
  by_cases nr : R=∅
  · simpa [nr,relabel] using g
  · obtain ⟨q,r⟩ := Q nr
    exact polygon_join g q rl r (by simp [h.ne.2.1]) h.only_side

theorem arrows_disjoint (h : Weld D p i j v L R) (o : Orientation D p O)
    (ha : a ∈ L) (hb : b ∈ R) :
    Disjoint (O a) ((O b).image (mapPair (fuse i j))) := by
  have fa := h.fork.sub.1 ha
  have fb := h.fork.sub.2 hb
  have oa := o.order _ fa
  have ob := o.order _ fb
  have left := disjoint_left.mp (o.separate _ fa _ h.face (h.not_triangle ha))
  have ne : b ≠ tri i j v := by rw [← tri_switch];exact h.swap.not_triangle hb
  have right := disjoint_left.mp (o.separate _ fb _ h.face ne)
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ xy im
  obtain ⟨⟨s,t⟩,st,e⟩ := mem_image.mp im
  have u := h.meet (in_vertices ha (oa.ends xy).1) (in_vertices hb (ob.ends st).1)
    (congrArg Prod.fst e)
  have w := h.meet (in_vertices ha (oa.ends xy).2) (in_vertices hb (ob.ends st).2)
    (congrArg Prod.snd e)
  have diff := oa.no_loop (h.disk.card _ fa) xy
  have lx := left xy
  have ry := right st
  rcases (o.order _ h.face).read (i:=i) (j:=j) (k:=v) (h.disk.card _ h.face) rfl with
    ⟨d,_⟩|⟨d,_⟩ <;>
    simp only [d,arrows,mem_insert,mem_singleton,Prod.mk.injEq] at lx ry <;> grind

theorem valid (h : Weld D p i j v L R) (g : Valid D p) :
    Valid (L ∪ relabel R (fuse i j)) p := by
  obtain ⟨O,o⟩ := g
  have left := o.restrict h.fork.sub.1
  have right := (o.restrict h.fork.sub.2).relabel _ h.injection
    (show ∀ k ∈ vertices R, p (fuse i j k) = p k from fun _ _ => fuse_coord h.zero _)
  apply left.glue right
  intro a ha b hb
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
  rw [relabelO_apply h.injection hc]
  exact h.arrows_disjoint o ha hc

end Weld
end Oct.Marked
