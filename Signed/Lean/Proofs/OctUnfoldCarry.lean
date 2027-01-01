import OctUnfoldMesh
import OctUnfoldBarrier
import OctUnfoldOrder

/-! Retain the whole prescribed trivalent tree in the final mesh,
including the lift of the original root and all fork endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace Oct.Unfold
open Oct.Marked Oct.Motion Oct.Motion.PlaneLift Oct.Lattice Oct.Lattice.Assembly
open Oct.Arbor Oct.Bridge.Rooted Oct.Extremal Oct.FixedType Oct.FixedType.Barrier Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {T : Mesh V} {a : Option M ↪ V} {q : V → Plane} {R : Tree M J}
  {t : ℝ} {l : M ⊕ J → ℝ} {U : Plane → T.Pt}
  {s : Finset Plane} {K L : Net} {P : List Plane} {w : Plane → Plane}
  {A : Skeleton M J} {f : Option M → Plane} {p : Tree.Node M J → Plane}

omit [Fintype J] in
theorem on_original (ord : Ordered A K f p) (names : univ.image f = s)
    (live : Direct.Live s K) (many : 2 ≤ s.card) (i : Tree.Node M J) : p i ∈ nodes K := by
  cases i with
  | none =>
    have name : p none = f none := ord.marks none
    rw [name]
    exact live.marks many (names ▸ mem_image_of_mem _ (mem_univ _))
  | some e =>
    rcases mem_neighbours.mp (ord.adj e) with a|a
    · exact mem_nodes.mpr ⟨_,a,.inr rfl⟩
    exact mem_nodes.mpr ⟨_,a,.inl rfl⟩

omit [Fintype J] in
theorem carry (ord : Ordered A K f p) (r : R.outgoing = A.out)
    (point : ∀ i, (w (p i)).pt = R.nodePoint t l i)
    (drawn : DrawingOf (w ∘ f) P L T.faces q (T.idx ∘ a) U)
    (seen : ∀ i, w (p i) ∈ P)
    (used : ∀ e ∈ K, w e.2 ∈ neighbours L (w e.1)) :
    Carried R T.faces (T.idx ∘ a) (Plane.pt ∘ q) t l (U ∘ w ∘ p) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have name : p (leaf i) = f i := by
      have h := ord.marks i
      cases i <;> exact h
    simp only [Function.comp_apply,name]
    exact drawn.corners i
  · intro i
    change (develop T.faces q (U (w (p i)))).pt = _
    rw [drawn.coords _ (seen i),point]
  · intro e
    have id : R.parent e = A.parent e := by simp only [Tree.parent,r,Skeleton.parent]
    have near : w (p (some e)) ∈ neighbours L (w (p (R.parent e))) := by
      rw [id]
      rcases mem_neighbours.mp (ord.adj e) with h|h
      · exact used _ h
      exact reverse (used _ h)
    have bound := drawn.nbr near
    rw [total,point,point,Rounded.G_sub_comm,R.difference] at bound
    exact bound

end Oct.Unfold

#print axioms Oct.Unfold.carry
