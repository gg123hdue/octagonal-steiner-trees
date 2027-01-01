import OctDirectChoice
import OctDirectCompassBase
import OctLatticeBox

/-! Joint primary and Euclidean minimization on the whole plane. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Marked Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K L : Net}

open Oct.Motion.PlaneLift
variable {R : ℝ}

def narrow (x y : Box.Square R) := chord (Box.pt x) (Box.pt y)

theorem narrow_travel : Travel (narrow (R:=R)) :=
  ⟨fun _ => chord_travel.refl _,fun _ _ => chord_travel.sym _ _,
    fun _ _ => chord_travel.nn _ _,fun _ _ _ => chord_travel.tri _ _ _⟩

theorem narrow_cont : Continuous (fun v : Box.Square R × Box.Square R => narrow v.1 v.2) := by
  simp [narrow,chord,Eucl,dot,Box.pt]
  fun_prop

theorem narrow_le (h : 0 ≤ R) (x y : Plane) :
    narrow (Box.project h x) (Box.project h y) ≤ chord x y := by
  have a := Box.clips h x.pt.1 y.pt.1
  have b := Box.clips h x.pt.2 y.pt.2
  unfold narrow chord Eucl
  apply Real.sqrt_le_sqrt
  simp only [dot,Box.pt,Box.project,Prod.fst_sub,Prod.snd_sub]
  rw [← sq,← sq,← sq,← sq]
  exact add_le_add (sq_le_sq.mpr a) (sq_le_sq.mpr b)

theorem intrinsic {X : Type*} (d : Plane → Plane → ℝ) (f : X → Plane)
    (Z : List (X × X)) : weight d (push f Z) = weight (fun x y => d (f x) (f y)) Z := by
  simp [push,weight,Function.comp_def]

/-- No compact ambient hypothesis on the plane and no prescribed list of types. -/
theorem choose_plane (many : 2 ≤ s.card) :
    ∃ K : Net, Chosen dist chord s K ∧ K.length ≤ 2*s.card-3 := by
  obtain ⟨R,h,fix⟩ := Box.contains s
  let B := s.image (Box.project h)
  have card : B.card = s.card := card_image_of_injOn (by
    intro x hx y hy eq
    exact (fix _ hx).symm.trans ((congrArg Box.pt eq).trans (fix _ hy)))
  obtain ⟨W,hw,lim⟩ := compact_choice Box.trip narrow_travel Box.cont narrow_cont
      (A:=B) (card.symm ▸ many)
  have net : Network s (push Box.pt W) := by
    intro x hx y hy
    have k := (hw.spans _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)).push Box.pt
    rwa [fix x hx,fix y hy] at k
  have eq : weight dist (push Box.pt W) = steiner dist s :=
    le_antisymm ((intrinsic dist Box.pt W).le.trans
      (hw.primary.le.trans (Box.lower s h))) (steiner_le travel net)
  refine ⟨_,⟨net,eq,?_⟩,by simpa [push,card] using lim⟩
  intro L n p
  have joins : Network B (push (Box.project h) L) := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact (n a ha b hb).push _
  have le : weight Box.metric (push (Box.project h) L) ≤ weight Box.metric W := by
    refine (weight_mono _ L (fun e _ => Box.nonexpansive h e.1 e.2)).trans ?_
    rw [p,←eq]
    exact (intrinsic dist _ _).le
  rw [intrinsic]
  exact (hw.dominates Box.trip joins le).trans (weight_mono _ L
    (fun e _ => narrow_le h e.1 e.2))

end Oct.Direct

#print axioms Oct.Direct.choose_plane
