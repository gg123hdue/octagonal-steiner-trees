import OctWeak

/-! The canonical coordinates of a surviving limit. No order on the disk
boundary or absence of global overlaps is required for the motion step. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Arbor
open Oct.Marked Oct.Motion Oct.Extremal Finset
open Oct.Bridge.Rooted (Limit)
open scoped Classical
variable {M J K : Type} [Fintype M] [Fintype J]
  [DecidableEq M] [DecidableEq K]
  {T : Mesh (Labels M K)} {q : Labels M K → Vec}
  {R : Tree M J} {s : ℝ} {l : M ⊕ J → ℝ} {p : Tree.Node M J → T.Pt}

def chosen (M K : Type) : Option M ↪ Labels M K :=
  ⟨Sum.inl,Sum.inl_injective⟩

theorem tags_eq (T : Mesh (Labels M K)) :
    univ.image (markedHome T (chosen M K)) = Index.tags T := by
  rw [home_eq]
  rfl

theorem arrange (h : Limit R T q (markedHome T (chosen M K)) p 0 s l)
    (full : ∀ e, 0 < l e)
    (interior : ∀ j, T.Interior (p (some (.inr j))))
    (edges : ∀ e, ∃ γ, T.StraightEdge q (p (R.parent e)) (p (some e)) γ) :
    ∃ z : Layout M J K, z.p = q ∧ z.l=l ∧ Nonempty (z.Regular T) := by
  let z : Layout M J K := ⟨R,l,s,q ∘ Sum.inr,full,h.lo,h.hi⟩
  have at0 : p none=T.atLabel (.inl none) := h.labels none
  have atM (i : M) : p (some (.inl i))=T.atLabel (.inl (some i)) := h.labels (some i)
  have eq : z.p=q := by
    funext i
    rcases i with (_|i)|i
    · have e := h.placed none
      rw [at0,T.at_coords,zero_add] at e
      exact e.symm
    · have e := h.placed (some (.inl i))
      rw [atM,T.at_coords,zero_add] at e
      exact e.symm
    · rfl
  refine ⟨z,eq,rfl,⟨p,at0,atM,interior,?_,?_⟩⟩
  · intro j
    rw [eq]
    have e := h.placed (some (.inr j))
    rw [zero_add] at e
    exact e
  · rw [eq]
    exact edges

end Oct.Arbor
