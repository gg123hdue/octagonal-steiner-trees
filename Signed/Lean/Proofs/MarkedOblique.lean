import MarkedRadial

/-!
A base of a nondegenerate sector cannot follow a boundary side. At
the first endpoint of such a base the supporting level would be
constant on both radial lines, contrary to noncollinearity.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Oct.Pressure Filter
open scoped Topology

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {x y z : T.Pt} {a b γ : ℝ → T.Pt} {t : ℝ} {i j : V} {u : XY}

theorem normal_collapse {x y : XY} (hu : u ≠ 0) (l : dot u x = 0) (r : dot u y = 0) :
    Lattice.det x y = 0 := by
  have f : u.1*Lattice.det x y = dot u x*y.2-dot u y*x.2 := by unfold Lattice.det dot;ring
  have g : u.2*Lattice.det x y = dot u y*x.1-dot u x*y.1 := by unfold Lattice.det dot;ring
  rw [l,r,zero_mul,zero_mul,sub_zero] at f g
  by_contra e
  exact hu (Prod.ext ((mul_eq_zero.mp f).resolve_right e) ((mul_eq_zero.mp g).resolve_right e))

omit [Finite V] in
theorem Wall.on_both (w : Wall T p i j u) (g : Strand T p z x a)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hx : (a t).val ∈ simplex {i,j})
    (free : ∀ k, a t ≠ T.atLabel k) :
    dot u (T.coords p x) = dot u (T.coords p z) ∧ dot u (T.coords p z) = dot u (p i) := by
  let F := fun z => dot u (T.coords p z)
  have c : ContinuousAt a t := (g.cont t ⟨ht.1.le,ht.2.le⟩).continuousAt
    (Icc_mem_nhds ht.1 ht.2)
  have line (v) (hv : v ∈ Set.Icc (0:ℝ) 1) : F (a v) = (1-v)*F z + v*F x := by
    unfold F
    rw [g.line v hv,mix,dot_add',dot_smul',dot_smul']
  have top := (line _ ⟨ht.1.le,ht.2.le⟩).symm.trans (w.full _ hx)
  have eq : F z = F x := by
    apply affine_top top
    filter_upwards [c.eventually (w.near _ hx free),Icc_mem_nhds ht.1 ht.2] with v k h
    rw [← line v h]
    exact k.1
  refine ⟨eq.symm,?_⟩
  rw [←eq] at top
  change F z = _
  linarith

theorem base_interior (hp : Positive T.faces (Mesh.placement p))
    (u : Strand T p z x a) (v : Strand T p z y b)
    (area : Lattice.det (T.coords p x - T.coords p z) (T.coords p y - T.coords p z) ≠ 0)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (left : ∀ i, a t ≠ T.atLabel i)
    (right : ∀ i, b t ≠ T.atLabel i) (g : Strand T p (a t) (b t) γ)
    (free : ∀ r ∈ Set.Ioo (0:ℝ) 1, ∀ i, γ r ≠ T.atLabel i) :
    T.StraightEdge p (a t) (b t) γ := by
  refine ⟨g.start,g.finish,g.cont,g.line,?_⟩
  intro r hr
  refine ⟨free r hr,?_⟩
  intro i j ne side k
  obtain ⟨n,w⟩ := side_wall hp ne side
  let F := fun z => dot n (T.coords p z)
  let W : Set T.Pt := {y | y.val ∈ simplex {i,j}}
  have cl : IsClosed W := (closed_simplex _).preimage continuous_subtypeVal
  have line (s) (hs : s ∈ Set.Icc (0:ℝ) 1) : F (γ s) = (1-s)*F (a t) + s*F (b t) := by
    unfold F
    rw [g.line s hs,mix,dot_add',dot_smul',dot_smul']
  have whole : ∀ s ∈ Set.Icc (0:ℝ) 1, γ s ∈ W :=
    contact_propagates (F:=F) g.cont cl line hr k w.full
      (fun s hs hs' => w.near _ hs' (free s hs))
  have l : a t ∈ W := by rw [←g.start]; exact whole 0 ⟨le_rfl,zero_le_one⟩
  have r : b t ∈ W := by rw [←g.finish]; exact whole 1 ⟨zero_le_one,le_rfl⟩
  exact area (normal_collapse w.ne (by rw [dot_sub',(w.on_both u ht l left).1,sub_self])
    (by rw [dot_sub',(w.on_both v ht r right).1,sub_self]))

end Oct.Marked
