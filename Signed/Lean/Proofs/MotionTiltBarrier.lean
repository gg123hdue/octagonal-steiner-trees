import MotionTiltThread
import MotionBary

/-! In a positive disk the three corners of a face distinguish a
point of that face from a point on any other sheet. A separating
edge gives a strict barrier for one of the three distances. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth
namespace Oct.Motion.Tilt

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V}
    {p : V → XY} {f : Face T.faces} {x y : T.Pt}

theorem sorted_face (c : T.Cycle) (f : Face T.faces) :
    ∃ a ∈ f.val, ∃ b ∈ f.val, ∃ d ∈ f.val, c.r a < c.r b ∧ c.r b < c.r d := by
  obtain ⟨u,v,w,uv,uw,vw,e⟩ := Finset.card_eq_three.mp (T.polygon.card _ f.property)
  have a : u ∈ f.val := by simp [e]
  have b : v ∈ f.val := by simp [e]
  have d : w ∈ f.val := by simp [e]
  have h := c.inj.ne uv
  have j := c.inj.ne uw
  have k := c.inj.ne vw
  rcases lt_or_gt_of_ne h with l|l
  · by_cases m : c.r v < c.r w
    · exact ⟨u,a,v,b,w,d,l,m⟩
    by_cases n : c.r u < c.r w
    · exact ⟨u,a,w,d,v,b,n,by omega⟩
    exact ⟨w,d,u,a,v,b,by omega,l⟩
  · by_cases m : c.r u < c.r w
    · exact ⟨v,b,u,a,w,d,l,m⟩
    by_cases n : c.r v < c.r w
    · exact ⟨v,b,w,d,u,a,n,by omega⟩
    exact ⟨w,d,v,b,u,a,by omega,l⟩

theorem separates_face (p : V → XY) (bad : y ∉ panel T.faces f) :
    ∃ b ∈ f.val, ∃ z ∈ panel T.faces f, z.val b = 0 ∧ T.between 0 p (T.atLabel b) y z := by
  have missing : ∃ k ∉ f.val, 0 < y.val k := by
    by_contra! h
    have zero : ∀ k ∉ f.val, y.val k = 0 := fun k hk =>
      le_antisymm (h k hk) (Mesh.nn y k)
    exact bad ⟨Mesh.nn y,zero,(Finset.sum_subset (Finset.subset_univ f.val)
      (f:=y.val) (fun i _ hi => zero i hi)).trans (Mesh.unit_sum y)⟩
  obtain ⟨k,hk,pos⟩ := missing
  obtain ⟨c,root,_⟩ := T.cycle_from k
  obtain ⟨a,ha,b,hb,d,hd,u,v⟩ := sorted_face c f
  have edge : T.shares a d := ⟨f,ha,hd⟩
  have out : c.outer a d k := Or.inl <| by
    have e := c.inj.ne (show k ≠ a from fun h => hk (h.symm ▸ ha))
    omega
  obtain ⟨g,hg⟩ := panel_cover y
  have neg : T.sweep (c.cut a d) y < 0 := by
    refine Finset.sum_neg' (fun i _ => ?_) ⟨k,Finset.mem_univ _,
      mul_neg_of_neg_of_pos (c.cut_negative.mpr out) pos⟩
    rcases (Mesh.nn y i).eq_or_lt with h|h
    · rw [← h,mul_zero]
    apply mul_nonpos_of_nonpos_of_nonneg _ h.le
    exact le_of_not_gt fun l => c.barred edge
      ⟨g,T.pos_mem hg h,T.pos_mem hg pos⟩ (c.cut_positive.mp l) out
  obtain ⟨_,_,route⟩ := T.rho_attains 0 p (T.atLabel b) y
  obtain ⟨z,hz,e⟩ := T.sweep_route 0 p (c.cut a d) route rfl
    (by rw [T.sweep_label]; exact c.cut_positive.mpr ⟨u,v⟩) neg
  obtain ⟨l,hl⟩ := panel_cover z
  have support : T.supported z a d := by
    rcases Mesh.balance_zero e with h|⟨i,j,hi,hj,x₁,x₂⟩
    · intro i ia id
      exact le_antisymm (le_of_not_gt fun t => c.cut_nonzero ia id (h i t)) (Mesh.nn z i)
    · exact (c.barred edge ⟨l,T.pos_mem hl hi,T.pos_mem hl hj⟩
        (c.cut_positive.mp x₁) (c.cut_negative.mp x₂)).elim
  exact ⟨b,hb,z,Mesh.supported_panel support ha hd,
    support b (fun e => u.ne (congrArg c.r e.symm)) (fun e => v.ne (congrArg c.r e)),hz⟩

end Oct.Motion.Tilt
