import OctLocalChainRay

/-! Soundness of the finite ray checks and the cross-pair test at the
joint. The small host at index 5 uses its own scale for its six marks. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Example
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch Oct.LocalBound Oct.GridProof
variable {i j v w : Grid} {C U : Finset Grid}



variable {n : ℕ} {e : Bool} {h : Pose}

theorem goal_mem (lo : 1 ≤ n) (hi : n ≤ 4) (e : Bool) : goalPose n e ∈ plans n e := by
  apply List.mem_append_left
  interval_cases n
  · exact List.mem_singleton_self _
  all_goals exact List.mem_append_right _ (List.mem_singleton_self _)

theorem chain_data (lo : 1 ≤ n) (hi : n ≤ 4) :
    testSide n false ∧ testSide n true ∧ dist (decode (goalPose n false |>.atN 5))
      (decode (goalPose n true |>.atN 5)) ≤ err ∧
      (child (goalPose n false)).realize.orient=(child (goalPose n true)).realize.orient := by
  have proof : chainCheck n := by
    interval_cases n
    · exact auditPath1
    · exact auditPath2
    · exact auditPath3
    exact auditPath4
  simp only [chainCheck,Bool.and_eq_true] at proof
  refine ⟨proof.1.1,proof.1.2,?_,?_⟩
  · rw [gap,← rate];exact mul_le_mul_of_nonneg_left (below_sound proof.2) unit_pos.le
  interval_cases n <;> rfl

theorem ray_bound {x : Pair} (ok : (child h).safe) (pass : testMark h x)
    (off : decode x ≠ decode (h.atN 5)) (m : ℕ) (v : Grid) (mem : v ∈ rect 0 0) :
    amount (tollAt h x) ≤ dist (decode x) (framePt (child h).realize (((m:ℤ),2*(m:ℤ))+v)) := by
  obtain ⟨j,hj,c⟩ := rect_point v mem
  simp only [testMark,Bool.or_eq_true,decide_eq_true_eq] at pass
  have test := List.all_eq_true.mp (pass.resolve_left fun e => off (congrArg decode e)) _ hj
  have b := beam_sound test m
  rw [dist_comm,Plane.dist_def,chain_ray ok m v c]
  change amount _ ≤ N (_ - coord x)
  rw [add_sub_right_comm,← coord_sub]
  unfold coord amount
  rw [smul_comm (m:ℝ) unit,← smul_add,N_smul,abs_of_pos unit_pos]
  exact mul_le_mul_of_nonneg_left b unit_pos.le

theorem splice {v : Plane}
    (p : Layout s A P) (q : Layout t B Q) (hs : v ∈ s) (ht : v ∈ t)
    (cross : ∀ x ∈ s, x ≠ v → ∀ y ∈ t, 0 < dist x y ∧ max (A x v) (B v y) ≤ dist x y) :
    Layout (s ∪ t) (fuse s v A B) (P++Q) := by
  have joint : s ∩ t = {v} := by
    ext x
    rw [mem_inter,mem_singleton]
    refine ⟨fun ⟨m,l⟩ => ?_,by rintro rfl;exact ⟨hs,ht⟩⟩
    by_contra apart
    have d := (cross x m apart x l).1
    rw [dist_self] at d
    exact lt_irrefl _ d
  refine .join ⟨rfl,joint,Images.two p,Images.two q⟩ p q ?_
  intro x hx y hy
  by_cases eq : x=v
  · subst x
    rw [← p.tracks _ hs _ hs,← q.tracks _ ht _ hy,(ultra s).self,max_eq_right ((ultra t).nonneg _ _)]
    exact under ht hy
  exact (cross x hx eq y hy).2

theorem extend_layout (lo : 1 ≤ n) (hi : n ≤ 4) (pass : testSide n e)
    (p : Layout s A (tree (plans n e))) (all : Ready (plans n e))
    (plan : Plan C Q) (first : (0,0) ∈ C)
    (spine : ∀ i ∈ C, ∃ m : ℕ, ∃ v ∈ rect 0 0, i=((m:ℤ),2*(m:ℤ))+v) :
    ∃ t B, Layout t B (tree (plans n e) ++ Q.map (child (goalPose n e)).realize.after) ∧
      s ⊆ t ∧ Room (Q.map (child (goalPose n e)).realize.after) err := by
  let h := goalPose n e
  have hm : h ∈ plans n e := goal_mem lo hi e
  have hs := List.all_eq_true.mp all _ hm
  have mb : h.realize ∈ tree (plans n e) := List.mem_map.mpr ⟨h,hm,rfl⟩
  have meet : decode (h.atN 5) ∈ h.realize.sites := index_in _ hs (show 5 ∈ tips by simp [tips])
  have old := p.tree.cover.member mb meet
  have check : (child h).safe ∧ between (child h).radius h.radius ∧ between h.radius ceilingPrice ∧
    ∀ u ∈ plans n e, between u.radius ceilingPrice ∧ ∀ i ∈ tips, testMark h (u.atN i) := by
    simp only [testSide,Bool.and_eq_true,List.all_eq_true] at pass
    exact ⟨pass.1.1.1,pass.1.1.2,pass.1.2,pass.2⟩
  have small := check.1
  have cost {a b : Alg} (test : between a b) : amount a ≤ amount b :=
    mul_le_mul_of_nonneg_left (between_sound test) unit_pos.le
  have overall : ∀ x y, A x y ≤ amount ceilingPrice := by
    refine height_bound p (by norm_num [amount,unit,val,ceilingPrice,prod,sint,mag,err]) ?_
    intro a ma
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp ma
    rw [u.size (List.all_eq_true.mp all _ mu)]
    exact cost (check.2.2.2 _ mu).1
  obtain ⟨B,q,low⟩ := scaled_plan (child h).realize plan
  have newSite : decode (h.atN 5) ∈ C.image (framePt (child h).realize) :=
    mem_image.mpr ⟨_,first,chain_begin _⟩
  refine ⟨_,_,splice p q old newSite ?_,subset_union_left,?_⟩
  · intro x hx off y hy
    obtain ⟨b,mb',mx⟩ := (p.tree.cover _).mp hx
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mb'
    obtain ⟨i,mi,rfl⟩ := (a.site_mem (List.all_eq_true.mp all _ ma)).mp mx
    obtain ⟨v,mv,rfl⟩ := mem_image.mp hy
    obtain ⟨m,w,mw,rfl⟩ := spine _ mv
    have clear := ray_bound small ((check.2.2.2 _ ma).2 i mi) off m w mw
    have firstCost : amount h.radius ≤ amount (tollAt h (a.atN i)) := by
      unfold tollAt;split
      · exact le_rfl
      exact cost check.2.2.1
    have covers : (child h).realize.scale ≤ amount (tollAt h (a.atN i)) :=
      ((child h).size small).le.trans ((cost check.2.1).trans firstCost)
    refine ⟨(child h).realize.pos.trans_le (covers.trans clear),max_le (le_trans ?_ clear)
      (((low ..).trans covers).trans clear)⟩
    unfold tollAt
    split
    next tip =>
      obtain ⟨j,mj,eq⟩ := List.any_eq_true.mp tip
      have member : decode (a.atN i) ∈ h.realize.sites :=
        (h.site_mem hs).mpr ⟨_,mj,congrArg decode (of_decide_eq_true eq)⟩
      rw [← p.tracks _ hx _ old]
      have cheaper := restrict (p.tree.cover.member mb) member meet
      rw [h.realize.level_eq _ member _ meet,Block.threshold] at cheaper
      rw [← h.size hs]
      split at cheaper <;> linarith only [cheaper,h.realize.pos]
    exact overall ..
  intro a ma
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp ma
  change 80*err ≤ (child h).realize.scale*b.scale
  rw [plan.packet.2 _ mb,mul_one,(child h).size small]
  exact (child h).valid small

end Oct.Example
#print axioms Oct.Example.extend_layout
