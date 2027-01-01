import OctLatticeParabola
import OctLatticeSeparation

/-!
Local polygonal arcs in a comparison polygon imply the entire leaf walk.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Bridge.Rooted Marked

namespace Wind
variable {i j k : ℕ} {o : Vec}

/-- Every point of the arc lies strictly above the other tangent lines. -/
def Inward (i : ℕ) (x : Branch o (mark i)) :=
  ∀ k, k ≠ i → ∀ e ∈ x.all, high k e.1 ∧ high k e.2

structure Clear (x : Branch o (mark i)) (y : Branch o (mark j)) : Prop where
  start : OpenTurn (-x.ray) y.ray
  tail : DisjointArc x.tail y.all
  first : DisjointArc [(o,x.next)] y.tail

variable {x : Branch o (mark i)} {y : Branch o (mark j)} {z : Branch o (mark k)}

theorem Clear.free (h : Clear x y) (ix : Inward i x) (iy : Inward j y)
    (ne : i ≠ j) : Branch.Free x y :=
  ⟨h.start,h.tail.separate,h.first.separate,⟨tangent i,iy i ne⟩,⟨tangent j,ix j ne.symm⟩⟩

theorem outside (iy : Inward j y) (n : i ≠ j) (m : i ≠ k) :
    Front o (mark i) (mark j) (mark k) :=
  ⟨tangent i,(iy i n _ List.mem_cons_self).1,above n,above m⟩

structure Flower (i j k : ℕ) where
  root : Vec
  first : Branch root (mark i)
  second : Branch root (mark j)
  third : Branch root (mark k)
  a : Inward i first
  b : Inward j second
  c : Inward k third
  ab : Clear first second
  bc : Clear second third
  ca : Clear third first
  turn : orient first.ray second.ray third.ray = -1

theorem Flower.order (F : Flower i j k) (ni : i ≠ j) (nj : j ≠ k) (nk : k ≠ i) :
    Around i j k :=
  around_of_ccw (oriented_ends (F.ab.free F.a F.b ni) (F.bc.free F.b F.c nj)
    (F.ca.free F.c F.a nk) (outside F.b ni nk.symm) (outside F.c nj ni.symm)
    (outside F.a nk nj.symm) F.turn (distinct_det ni nj nk))

end Wind

variable {M J : Type} [Fintype M] [Fintype J] {T : Topology M J}
    {τ : Motion.Colour ≃ Motion.Colour} {x y : Limb M J}
    {rank : Option M → ℕ} {a : Option M}

/-- Only the abstract comparison arcs are supplied, with their initial order
at the common junction, strict support and disjointness of separate pieces. -/
def Tripods (T : Topology M J) (τ : Motion.Colour ≃ Motion.Colour)
    (rank : Option M → ℕ) : Prop :=
  ∀ (e : M ⊕ J) (j : J) (u v w : Limb M J),
    Glued T τ (.fork e j u v) w →
    ∀ a ∈ w.marks, ∀ b ∈ u.marks, ∀ c ∈ v.marks,
      Nonempty (Wind.Flower (rank a) (rank b) (rank c))

theorem Tripods.order (h : Tripods T τ rank) (inj : Function.Injective rank) :
    TripodOrder T τ rank := by
  intro e j u v w q a ha b hb c hc
  obtain ⟨f⟩ := h e j u v w q a ha b hb c hc
  have nd := q.marks.nodup_iff.mpr (Finset.nodup_toList _)
  change ((u.marks ++ v.marks) ++ w.marks).Nodup at nd
  obtain ⟨uv,_,ww⟩ := List.nodup_append.mp nd
  have bc := (List.nodup_append.mp uv).2.2
  exact f.order
    (fun t => ww b (List.mem_append_left _ hb) a ha (inj t).symm)
    (fun t => bc b hb c hc (inj t))
    (fun t => ww c (List.mem_append_right _ hc) a ha (inj t))

theorem ordered_leaves {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}
    (U : Developed D p) (home : Option M ≃ Label D)
    (q : Glued T τ x y) (h : Tripods T τ (serial U home))
    (head : ∃ l, x.marks++y.marks = a::l) (first : U.rim.key 1 = home a) :
    (x.marks++y.marks).map home = Bridge.run U.rim.key 1 U.rim.m :=
  leaf_order U home q (h.order (serial_injective U home)) head first

end
end Oct.Lattice
