import OctSignedCase
import OctFixedSix
import MarkedIntake

/-! Fixed coloured trees on weak octagonal disks. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

open Oct.Lattice.Assembly
variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

variable [Fintype V] [Fintype M] [Fintype J] [DecidableEq M]

theorem centered_six (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5)
    (h : Limit A T p (markedHome T a) Y 0 s l)
    (positive : 0 < ∑ e, l e) (budget : (∑ e, l e) ≤ Oct.alpha * plain T.faces (anchors T a) p) :
    Single ((anchors T a).image (fun i => dev p i.val)) := by
  obtain ⟨_,_,edges⟩ := h.regular many (by rw [home_eq]; exact budget)
  obtain ⟨W,dw,fw,U,b,q,Z,_,f,sites,high,_⟩ :=
    intake (a:=a) (A:=A) (Y:=Y) many small h.pos h.labels h.placed edges
      h.lo h.hi h.nonneg positive budget
  have k := (fixed_six many small f high).2.2.2.2.1
  let C : Block := ⟨0,∑ e, l e,positive,id,.base⟩
  have r := k.similar C
  rw [←home_eq,image_image,image_image] at r
  rw [←home_eq,image_image]
  have e : (fun i => C.place (dev q ((markedHome U b) i).val)) =
      (fun i => dev p ((markedHome T a) i).val) := by
    funext i
    apply Plane.ext
    change (0:Vec) + (∑ e,l e) • q (b i) = p (a i)
    rw [sites,sub_zero,smul_inv_smul₀ positive.ne',zero_add]
  simp only [Function.comp_def] at r ⊢
  rwa [e] at r

theorem signed_six : SignedCase 6 := by
  intro M J V _ _ _ _ _ _ T a p A s l Y many count h positive budget
  exact centered_six many (by omega) h positive budget

end Oct.FixedType
