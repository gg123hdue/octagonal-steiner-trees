import OctUnfoldArc

/-! Pointwise decoding preserves every marked corner and has the exact
intrinsic chord cost along each chosen chain. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Unfold
open Oct.Marked Oct.Motion Oct.Lattice Oct.Smooth Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {T : Complex V} {p : V → Plane}
    {D B : Complex (Copy V)} {x y z : Plane} {a b c : Finset (Copy V)}

variable {u : Spot (Copy V) Plane → Point D}

structure Reads (T : Complex V) (p : V → Plane) (D : Complex (Copy V))
    (u : Spot (Copy V) Plane → Point D) : Prop where
  spot : ∀ {x a}, At T p D x a →
    (u (a,x)).val ∈ simplex a ∧ develop D (pull p) (u (a,x)) = x
  mark : ∀ i : Label D, u (vertexSpot (pull p) i.val) = asPoint D i

theorem decode (g : TriMesh T) (s : Sheet T D) : ∃ u, Reads T p D u := by
  obtain ⟨u,good,marks⟩ := s.polygon.decode (pull p)
  exact ⟨u,fun {_ _} h => good _ h.panel (h.rep g s),marks⟩

theorem Run.cost (h : Run T p D x a y b) (r : Reads T p D u) (s : Sheet T D)
    (xa : At T p D x a) (yb : At T p D y b) :
    gauge D (Plane.pt ∘ pull p) (u (a,x)) (u (b,y)) ≤ total x y := by
  let d := Rounded.ofPlane 0 ∘ develop D (pull p)
  have joined (v w : Point D) : Joined (panel D) d v w :=
    (s.polygon.solid (pull p) v w).changeDev d
  induction h with
  | @tile x y a b m hm ha hb =>
    have qa : u (a,x) ∈ panel D ⟨m,hm⟩ := simplex_subset ha (r.spot xa).1
    have qb : u (b,y) ∈ panel D ⟨m,hm⟩ := simplex_subset hb (r.spot yb).1
    change intrinsic (panel D) d _ _ ≤ _
    rw [intrinsic_same_face _ qa qb]
    simp only [d,Function.comp_apply,(r.spot xa).2,(r.spot yb).2]
    exact le_rfl
  | @paste x y z a b c _ _ mid eq l q =>
    rw [←eq]
    exact ((joined _ (u (b,y))).triangle (joined _ _)).trans (add_le_add (l xa mid) (q mid yb))

end Oct.Unfold

#print axioms Oct.Unfold.Run.cost
