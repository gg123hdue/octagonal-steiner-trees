import OctGuardMinimal
import OctGuardSource

/-! Separation of marked fibres at a fixed signed tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType.Barrier
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

variable {M J : Type} [Fintype M] [DecidableEq M] [Fintype J]
    {A : Tree M J} {many : 6 ≤ Fintype.card M} {k : ℕ} {d : ℝ}

theorem Max.ban (h : Max A many k d) (nc : NoCollision (Fintype.card M))
    (no : Smallest A k) : False := by
  obtain ⟨T,_,w,u,e,r,empty,mode,U,Y,f,pos,same,mesh,scaled⟩ :=
    completion_maximum_retile A (reward many k) d many
      (reward_ok many k) h.here h.upper
      (fun T _ w u e r => by
        obtain ⟨U,run,g,_⟩ := h.retile nc no u e r
        exact ⟨U,Set.mem_univ _,run,g⟩)
      (fun T _ w u e r _ => by
        obtain ⟨_,_,_,cap⟩ := h.retile nc no u e r
        exact ⟨cap,separate_nodes (h.protect nc u e r)⟩)
      (fun T _ n z _ _ => Reward.guard_support T n z (card many k) (rim_sides T (marks M k)))
  have zero : k = 0 := by
    by_contra nk
    exact empty.false ⟨0,by omega⟩
  subst k
  have tips := (h.protect nc u e r).tips (by omega)
  have ok : 1 ≤ Oct.alpha * plain U.faces (anchors U (marks M 0)) w.1 := by
    rw [anchors,plain_eq,same]
    exact e.ge
  exact impossible many ⟨pos,mesh,scaled,ok,_,_,_,mode,f⟩ mode f tips

omit [DecidableEq M] in
theorem ban {V : Type} [Fintype V] [DecidableEq V] {T : Mesh V}
    {a : Option M ↪ V} {p : V → XY}
    {s : ℝ} {l : M ⊕ J → ℝ} {Y : Node M J → T.Pt}
    (many : 6 ≤ Fintype.card M) (nc : NoCollision (Fintype.card M))
    (b : Separate A T a p s l Y) : False := by
  obtain ⟨W,dw,fw,U,c,q,Z,_,f,_,v,_,_,_,pos,_,_⟩ := b.freeze (by omega)
  obtain ⟨k,_,t⟩ := visit f v pos (b.tips (by omega))
  obtain ⟨j,d,h,no⟩ := smallest many t
  exact h.ban nc no

end Oct.FixedType.Barrier