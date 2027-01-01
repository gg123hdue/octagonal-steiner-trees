import MotionPreserve

/-! Transfer of an actual regular tree and the corresponding intrinsic
objective, in addition to the bijection between labelled disks. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked
namespace Oct.Motion.Layout
variable {M J K : Type} [Fintype M] [Fintype K] [DecidableEq M] [DecidableEq K]
    {z : Layout M J K} {T U : Mesh (Labels M K)}

def Regular.retile (h : z.Regular T) (F : T.Retile U z.p)
    (hp : Positive T.faces (Mesh.placement z.p))
    (hu : Positive U.faces (Mesh.placement z.p)) : z.Regular U where
  site := F.homeo ∘ h.site
  root := (congrArg F.homeo h.root).trans (F.label _)
  mark i := (congrArg F.homeo (h.mark i)).trans (F.label _)
  inner j := F.interior hp hu (h.inner j)
  developed j := (F.coords _).trans (h.developed j)
  straight e := by
    obtain ⟨u,hu'⟩ := h.straight e
    exact ⟨_,F.straight hp hu hu'⟩

theorem bill_retile {p : Labels M K → XY} (F : T.Retile U p) :
    bill U p = bill T p := F.network_eq (marked M K)

end Oct.Motion.Layout
