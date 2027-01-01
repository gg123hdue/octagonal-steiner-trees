import MarkedSteiner

/-! Extract a growing straight tree from any finite plane network, including
those with redundant components, repeated edges and zero edges. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST
open scoped Classical
namespace Oct.Motion.PlaneLift

theorem travel : Travel (dist : Plane → Plane → ℝ) :=
  ⟨dist_self,dist_comm,fun _ _ => dist_nonneg,dist_triangle⟩

theorem grow {s : Finset Plane} {w : ℝ} (h : TreeCost dist s w) (ne : s.Nonempty) :
    ∃ P K, PlaneTree P K ∧ (∀ x ∈ s, x ∈ P) ∧ weight dist K = w := by
  induction h with
  | nil => simp at ne
  | point x => exact ⟨_,_,.root x,by simp,rfl⟩
  | @edge a x y w old _ hy ih =>
    obtain ⟨P,K,T,hit,e⟩ := ih ⟨_,hy⟩
    refine ⟨_,_,.grow T (hit _ hy) x,?_,?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|h
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (hit z h)
    · rw [weight_cons,e]
      exact congrArg (· + w) (dist_comm y x)

theorem extract {s : Finset Plane} {L : List (Plane × Plane)}
    (net : Network s L) (ne : s.Nonempty) :
    ∃ P K, PlaneTree P K ∧ (∀ x ∈ s, x ∈ P) ∧ weight dist K ≤ weight dist L := by
  obtain ⟨r,hr⟩ := ne
  have reach : Reaches {r} s L := fun P hp hm y hy =>
    (net _ hr _ hy P hm).mp (hp _ (Finset.mem_singleton_self _))
  obtain ⟨U,w,sub,h,le,_⟩ := reach.advance travel (.point r)
  obtain ⟨P,K,T,hit,e⟩ := grow h ⟨r,sub hr⟩
  exact ⟨P,K,T,fun x h => hit x (sub h),e.trans_le (by simpa using le)⟩

end Oct.Motion.PlaneLift
