import MarkedScale
import BridgeBare

/-!
An auxiliary label on a smaller base yields two certified radial paths
in the actual disk distance. The labels of this certificate are never
restricted to the marked terminals.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Oct.Bridge.Collapse Oct.Lattice

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {x y z : T.Pt} {a b γ : ℝ → T.Pt} {t : ℝ}
  {i j : Label T.faces}

theorem base_length (u : Strand T p z x a) (v : Strand T p z y b)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (g : Strand T p (a t) (b t) γ) :
    T.oct p (a t) (b t) = t*N (T.coords p x - T.coords p y) := by
  rw [g.exact_cost,u.line t ht,v.line t ht,
    show mix t (T.coords p z) (T.coords p x) - mix t (T.coords p z) (T.coords p y) =
      t • (T.coords p x - T.coords p y) by unfold mix;module,N_smul,abs_of_nonneg ht.1]

theorem radial_of_seed (hp : Positive T.faces (Mesh.placement p))
    (u : T.StraightEdge p z (asPoint T.faces i) a)
    (v : T.StraightEdge p z (asPoint T.faces j) b)
    (seed : ∃ s ∈ Set.Ioc (0:ℝ) 1, Sight T p (a s) (b s)) :
    Radial (labelDist T.faces (Extremal.dev p)) i j
      (T.oct p z (asPoint T.faces i)) (T.oct p z (asPoint T.faces j))
      (N (T.coords p (asPoint T.faces i) - T.coords p (asPoint T.faces j))) := by
  rcases base_or_label hp u v seed with ⟨_,g⟩ | ⟨t,ht,γ,g,r,hr,k,e⟩
  · exact Radial.full g.exact_cost.le
  have l : Strand T p z (asPoint T.faces i) a := ⟨u.start,u.finish,u.cont,u.line⟩
  have w : Strand T p z (asPoint T.faces j) b := ⟨v.start,v.finish,v.cont,v.line⟩
  have tt : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have rr : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2.le⟩
  refine Radial.stop (T.idx k) t (T.oct p (a t) (γ r)) (T.oct p (γ r) (b t))
    ht.1 ht.2 (T.polygon.joined _ _ _).nonneg (T.polygon.joined _ _ _).nonneg ?_ ?_ ?_
  · rw [g.left rr,g.right rr,base_length l w tt g]
    ring
  · change T.oct p (asPoint T.faces i) (T.atLabel k) ≤ _
    rw [←e,← l.right tt,T.oct_symm p (a t)]
    exact T.oct_triangle p _ _ _
  · change T.oct p (T.atLabel k) (asPoint T.faces j) ≤ _
    rw [←e,← w.right tt,add_comm]
    exact T.oct_triangle p _ _ _

theorem radial (hp : Positive T.faces (Mesh.placement p)) (inside : T.Interior z)
    (u : T.StraightEdge p z (asPoint T.faces i) a)
    (v : T.StraightEdge p z (asPoint T.faces j) b) :
    Radial (labelDist T.faces (Extremal.dev p)) i j
      (T.oct p z (asPoint T.faces i)) (T.oct p z (asPoint T.faces j))
      (N (T.coords p (asPoint T.faces i) - T.coords p (asPoint T.faces j))) :=
  radial_of_seed hp u v (radial_seed hp inside.1
    (x:=asPoint T.faces i) (y:=asPoint T.faces j)
    ⟨u.start,u.finish,u.cont,u.line⟩ ⟨v.start,v.finish,v.cont,v.line⟩)

end Oct.Marked
