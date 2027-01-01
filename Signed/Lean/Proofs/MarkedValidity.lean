import MarkedOverlap
import MarkedNormal

/-!
The local chart and oriented definitions of a positive triangulated disk
are equivalent. This connects the straight-tree lift, which directly
constructs charts, with the determinant description used in degeneration.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset

variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane} {a : Finset V}
  {i j u v : V}

theorem Positive.no_zero (pos : Positive D p) : NoZero D p := by
  intro a ha i hi j hj ne eq
  let x : Label D := ⟨i,in_vertices ha hi⟩
  let y : Label D := ⟨j,in_vertices ha hj⟩
  have e : develop D p (asPoint D x) = develop D p (asPoint D y) := by
    rw [develop_vertex,develop_vertex];exact eq
  have h := pos ⟨a,ha⟩ ⟨a,ha⟩ (Or.inl rfl) (asPoint D x) (dirac_mem hi)
    (asPoint D y) (dirac_mem hj) e
  have k : dirac i i=dirac j i := congrArg (fun z : Point D => z.val i) h
  simp [dirac,ne] at k

theorem Positive.not_flat (pos : Positive D p) (g : Polygon D) (a : Finset V) (ha : a ∈ D) :
    ¬ Flat p a := by
  intro bad
  obtain ⟨i,j,k,eq,u,v⟩ := longest p (g.card _ ha)
  obtain ⟨t,ht,et⟩ := pos.no_zero.between g ha eq bad u v
  obtain ⟨_,ik,jk⟩ := three_distinct (i:=i) (j:=j) (k:=k) (g.card _ ha) eq
  have ia : i ∈ a := by simp [eq,tri]
  have ja : j ∈ a := by simp [eq,tri]
  have ka : k ∈ a := by simp [eq,tri]
  let w := blend (dirac i) (dirac j) t
  have hw : w ∈ simplex a :=
    blend_simplex (dirac_mem ia) (dirac_mem ja) ⟨ht.1.le,ht.2.le⟩
  let x : Point D := ⟨w,a,ha,hw⟩
  let y : Point D := ⟨dirac k,a,ha,dirac_mem ka⟩
  have equality : develop D p x = develop D p y := by
    change evaluate p (vertices D) w = evaluate p (vertices D) (dirac k)
    unfold w
    rw [evaluate_blend,vertex_eval p (in_vertices ha ia),vertex_eval p (in_vertices ha ja),
      vertex_eval p (in_vertices ha ka),et]
  have same := pos ⟨a,ha⟩ ⟨a,ha⟩ (Or.inl rfl) x hw y (dirac_mem ka) equality
  have h : w k=dirac k k := congrArg (fun z : Point D => z.val k) same
  simp [w,blend,dirac,Ne.symm ik,Ne.symm jk] at h

def StrictOrder (p : V → Plane) (a : Finset V) (L : Finset (V × V)) :=
  ∃ i j k, a=tri i j k ∧ L=arrows i j k ∧ 0 < turn (p i) (p j) (p k)

theorem strict_order_exists (p : V → Plane) (n : a.card=3) (nf : ¬ Flat p a) :
    ∃ L, StrictOrder p a L := by
  obtain ⟨i,j,k,_,_,_,eq⟩ := card_eq_three.mp n
  have ne := (flat_iff p n eq).not.mp nf
  rcases lt_or_gt_of_ne ne with neg|pos
  · exact ⟨_,j,i,k,eq.trans (tri_switch i j k).symm,rfl,by rw [turn_rev];exact neg_pos.mpr neg⟩
  · exact ⟨_,i,j,k,eq,rfl,pos⟩

theorem StrictOrder.face {L : Finset (V × V)} (h : StrictOrder p a L)
    (mem : (i,j) ∈ L) : ∃ u, a=tri i j u ∧ 0 < turn (p i) (p j) (p u) := by
  obtain ⟨x,y,z,rfl,rfl,hz⟩ := h
  simp only [arrows,mem_insert,mem_singleton,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,rfl,hz⟩
  · exact ⟨_,(tri_shift _ _ _).symm,by rwa [turn_rotate]⟩
  · exact ⟨_,tri_shift _ _ _,by rwa [turn_rotate] at hz⟩

theorem Positive.valid (pos : Positive D p) (g : Polygon D) : Valid D p := by
  have pick (a : Finset V) : ∃ L, a ∈ D → StrictOrder p a L := by
    by_cases h : a ∈ D
    · obtain ⟨L,l⟩ := strict_order_exists p (g.card _ h) (pos.not_flat g a h)
      exact ⟨L,fun _ => l⟩
    · exact ⟨∅,fun k => (h k).elim⟩
  choose O cycle using pick
  refine ⟨O,⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨i,j,u,e,s,b⟩ := cycle a ha
    exact ⟨i,j,u,e,s,b.le⟩
  · intro a ha b hb ne
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ ea eb
    obtain ⟨u,rfl,f⟩ := (cycle _ ha).face ea
    obtain ⟨v,rfl,k⟩ := (cycle _ hb).face eb
    exact ne (pos.no_overlap g ha hb f k)

theorem charts_iff (g : Polygon D) (p : V → Plane) :
    Positive D p ↔ Valid D p ∧ ∀ a ∈ D, ¬ Flat p a :=
  ⟨fun h => ⟨h.valid g,h.not_flat g⟩,fun h => h.1.positive g h.2⟩

end Oct.Marked
