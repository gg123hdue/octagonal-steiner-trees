import OctLatticeConsec

/-!
Local ordered stars and their two exposed ends.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset
variable {V : Type*} [DecidableEq V] {D D' : Complex V} {p : V → Plane}
    {i j k x y z w : V} {l : List V}

/-- A list of every neighbour, whose consecutive entries are exactly the
counterclockwise triangles incident to the center. -/
structure Star (D : Complex V) (p : V → Plane) (x : V) (l : List V) : Prop where
  nd : l.Nodup
  spoke : ∀ y, y ∈ l ↔ Side D x y
  face : ∀ y z, Consec l y z ↔ Left D p x y z

theorem Star.head (s : Star D p x l) (h : Regular D p) (e : Exposed D p x y) :
    ∃ t, l=y::t := by
  obtain ⟨⟨k,hk⟩,hn⟩ := e
  refine (start_iff s.nd).mpr ⟨(s.spoke _).mpr (h.side hk),?_⟩
  rintro ⟨w,hw⟩
  exact hn ⟨w,((s.face _ _).mp hw).rotate.rotate⟩

theorem Star.last (s : Star D p x l) (h : Regular D p) (e : Exposed D p y x) :
    ∃ t, l=t++[y] := by
  obtain ⟨⟨k,hk⟩,hn⟩ := e
  refine (finish_iff s.nd).mpr ⟨(s.spoke _).mpr (h.side hk).rev,?_⟩
  rintro ⟨w,hw⟩
  exact hn ⟨w,(s.face _ _).mp hw⟩

theorem Star.split (s : Star D p x l) (h : Regular D p)
    (e : Exposed D p x y) (f : Exposed D p z x) (ne : y ≠ z) :
    ∃ t, l = y::(t++[z]) := by
  obtain ⟨u,hu⟩ := s.head h e
  obtain ⟨(_|⟨w,v⟩),hv⟩ := s.last h f
  · exact (ne (List.cons.inj (hu.symm.trans hv)).1).elim
  · have hh := (List.cons.inj (hu.symm.trans hv)).1
    subst w
    exact ⟨v,hv⟩

theorem Star.triangle {a : Finset V} (h : Regular {a} p) (u : Left {a} p i j k) :
    Star {a} p i [j,k] := by
  have eq := (mem_singleton.mp u.1).symm
  have n := h.size _ (mem_singleton_self _)
  obtain ⟨hij,hik,hjk⟩ := three_distinct n eq
  refine ⟨by simp [hjk],?_,?_⟩
  · intro y
    constructor
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl)
      · exact h.side u
      · exact (h.side u.rotate.rotate).rev
    rintro ⟨hne,t,ht,_,hy⟩
    rw [mem_singleton.mp ht,eq] at hy
    simpa [hne.symm] using hy
  · intro y z
    rw [Consec.pair_iff]
    constructor
    · rintro ⟨rfl,rfl⟩; exact u
    intro g
    have hz := (mem_singleton.mp g.1).symm
    rcases reorder n eq hz with he|he|he|he|he|he
    · exact ⟨he.2.1.symm,he.2.2.symm⟩
    · exact (hij he.1).elim
    · exact (hik he.1).elim
    · exact (hij he.1).elim
    · rw [he.2.1,he.2.2] at g
      exact (u.not_rev g.rotate.rotate).elim
    · exact (hik he.1).elim

theorem side_union :
    Side (D ∪ D') x y ↔ Side D x y ∨ Side D' x y := by
  constructor
  · rintro ⟨hn,a,ha,hx,hy⟩
    exact (mem_union.mp ha).imp (fun g => ⟨hn,a,g,hx,hy⟩) (fun g => ⟨hn,a,g,hx,hy⟩)
  rintro (⟨hn,a,ha,hx,hy⟩|⟨hn,a,ha,hx,hy⟩)
  · exact ⟨hn,a,mem_union_left _ ha,hx,hy⟩
  · exact ⟨hn,a,mem_union_right _ ha,hx,hy⟩

theorem left_union :
    Left (D ∪ D') p x y z ↔ Left D p x y z ∨ Left D' p x y z := by
  simp only [Left,mem_union]
  tauto

theorem Star.keep (s : Star D p x l) (fresh : x ∉ vertices D') : Star (D ∪ D') p x l := by
  refine ⟨s.nd,?_,?_⟩
  · intro y
    exact (s.spoke y).trans (side_union.trans (or_iff_left (fun e => fresh e.src))).symm
  · intro y z
    have hn : ¬ Left D' p x y z := fun g => fresh (in_vertices g.1 (by simp))
    rw [left_union,or_iff_left hn,s.face]

theorem Star.prepend (s : Star D p x (z::l)) (g : Star D' p x [y,z])
    (fresh : y ∉ vertices D) : Star (D' ∪ D) p x (y::z::l) := by
  refine ⟨List.nodup_cons.mpr ⟨fun u => fresh ((s.spoke _).mp u).rev.src,s.nd⟩,?_,?_⟩
  · intro w
    rw [side_union,← g.spoke,← s.spoke]
    simp only [List.mem_cons,List.not_mem_nil]
    tauto
  · intro a b
    rw [left_union,← g.face,← s.face,Consec.pair_iff,Consec.cons_iff]
    simp

theorem Star.append_one (s : Star D p x (l++[z])) (g : Star D' p x [z,y])
    (fresh : y ∉ vertices D) : Star (D' ∪ D) p x ((l++[z])++[y]) := by
  refine ⟨?_,?_,?_⟩
  · rw [List.nodup_append]
    refine ⟨s.nd,by simp,?_⟩
    intro a ha b hb he
    rw [List.mem_singleton.mp hb] at he
    exact fresh (he ▸ ((s.spoke _).mp ha).rev.src)
  · intro w
    rw [side_union,← g.spoke,← s.spoke]
    simp only [List.mem_append,List.mem_cons]
    tauto
  · intro a b
    rw [left_union,← g.face,← s.face,Consec.pair_iff,Consec.snoc_iff]
    have hh : (∃ w, l++[z] = w++[a]) ↔ z=a := by
      constructor
      · rintro ⟨w,hw⟩
        have he := congrArg List.reverse hw
        simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at he
        exact (List.cons.inj he).1
      · rintro rfl
        exact ⟨l,rfl⟩
    rw [hh,and_comm (a:=y=b)]

end
end Oct.Lattice
