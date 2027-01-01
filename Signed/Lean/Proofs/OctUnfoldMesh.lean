import OctUnfoldDrawing
import OctIsom

/-! Remove unused vertex names and retain all endpoint, mark, and distance
data required in the motion chart. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
noncomputable section
namespace Oct.Unfold
open Oct.Marked Oct.Motion Oct.Lattice Oct.Smooth Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {T : Complex V} {p : V → Plane}
    {D B : Complex (Copy V)} {x y z : Plane} {a b c : Finset (Copy V)}

variable {I : Type} [DecidableEq I] [Fintype I] {f : I → Plane}
    {P : List Plane} {K : List (Plane × Plane)} {m : I → Label T} {U : Plane → Point T}

theorem DrawingOf.nbr (w : DrawingOf f P K T p m U) (n : y ∈ neighbours K x) :
    gauge T (Plane.pt ∘ p) (U x) (U y) ≤ total x y := by
  rcases mem_neighbours.mp n with e|e
  · exact w.cost (x,y) e
  have g := (w.poly.joined p (U x) (U y)).changeDev (Rounded.ofPlane 0 ∘ develop T p)
  change intrinsic (panel T) (Rounded.ofPlane 0 ∘ develop T p) _ _ ≤ _
  rw [g.comm,total_symm]
  exact w.cost (y,x) e

theorem DrawingOf.mesh (w : DrawingOf f P K T p m U) (st : Straight f P K) (root : I) :
    ∃ (D : Mesh (Label T)) (q : Label T → Plane) (a : I ↪ Label T),
      ∃ v, DrawingOf f P K D.faces q (D.idx ∘ a) v := by
  have inj : Function.Injective m := by
    intro i j eq
    apply st.distinct
    have d := w.coords _ (st.sites i)
    have b := w.coords _ (st.sites j)
    rw [w.corners,eq] at d
    rw [w.corners] at b
    exact d.symm.trans b
  let : Nonempty (Label T) := ⟨m root⟩
  obtain ⟨B,q,e,all,name⟩ := relabel_full T p (Equiv.refl _)
  let D : Mesh (Label T) := ⟨B,e.polygon w.poly,fun i => all.symm ▸ mem_univ i⟩
  let a : I ↪ Label T := ⟨m,inj⟩
  have label : D.idx ∘ a = e.label ∘ m := by
    funext i
    exact Subtype.ext (name (m i)).symm
  refine ⟨D,q,a,e.point ∘ U,?_⟩
  rw [label]
  refine ⟨D.polygon,e.positive w.poly w.pos,?_,?_,?_,?_⟩
  · intro i
    simp only [Function.comp_apply,w.corners,e.point_lab]
    rfl
  · intro x hx
    exact (e.develop_point _).trans (w.coords x hx)
  · intro z hz
    have move := e.metric w.poly (Rounded.ofPlane 0) (U z.1) (U z.2)
    exact move.trans_le (w.cost z hz)
  · rw [←image_image]
    have eq := e.price_eq w.poly id (univ.image m)
    rw [show wire B q id = labelDist B q by rfl, show wire T p id = labelDist T p by rfl] at eq
    exact w.price.trans_eq eq.symm

end Oct.Unfold

#print axioms Oct.Unfold.DrawingOf.mesh
