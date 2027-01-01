import OctUnfoldCarry
import OctUnfoldStraight
import OctUnfoldPrice

/-! A normalized full equality component in any common motion frame is
the six-site model. This concerns its specified drawing, not an infimum. -/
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

theorem place (ord : Ordered A K f p) (r : R.outgoing = A.out)
    (distinct : Function.Injective f) (sites : univ.image f = s)
    (live : Direct.Live s K) (many : 2 ≤ s.card) (span : Span s K)
    (m : 2 ≤ Fintype.card M)
    {c : ℝ} (pc : 0 < c) (sc : ∀ x y, dist (w x) (w y) = c * dist x y)
    (point : ∀ i, (w (p i)).pt = R.nodePoint t l i)
    (lo : 0 ≤ t) (hi : t ≤ 1) (nn : ∀ e, 0 ≤ l e) (one : ∑ e, l e = 1)
    (lev : c * (alpha * terminalPrice s) = 1) :
    Fintype.card M = 5 ∧ (t = 0 ∨ t = 1) ∧
    Rigid R (fun i => factor M • R.nodePoint t l i) := by
  have inj : Function.Injective w := by
    intro x y eq
    have z := sc x y
    rw [eq,dist_self] at z
    exact dist_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_left pc.ne')
  obtain ⟨P,L,h,ds,seen,used⟩ := straight live many span pc sc inj distinct sites
  obtain ⟨D,v,b,W,lift⟩ := draw h ds none
  obtain ⟨T,q,a,U,drawing⟩ := lift.mesh h none
  have carry0 := carry (T:=T) (a:=a) (U:=U) ord r point drawing
    (fun i => seen _ (on_original ord sites live many i)) used
  have inject : Function.Injective (R.nodePoint t l) := by
    intro i j eq
    rw [← point i,← point j] at eq
    exact ord.inj (inj (Plane.ext eq))
  have level : 1 ≤ alpha * plain T.faces (anchors T a) (Plane.pt ∘ q) := by
    have pd := (price_scale sites pc sc).trans drawing.price
    rw [anchors,endsAt,image_image]
    calc
      1 = alpha * (c * terminalPrice s) := by rw [←lev];ring
      _ ≤ _ :=  mul_le_mul_of_nonneg_left pd alpha_pos.le
  exact force (separate carry0 inject lo hi nn one (drawing.pos.valid drawing.poly) level) m

end Oct.Unfold

#print axioms Oct.Unfold.place
