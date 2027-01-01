import OctLocalChainMove

/-! Exact attainment, including odd counts and arbitrary saturated counts. -/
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



open Metric

def LocalHit (m : ℕ) : Prop :=
  ∃ (s t : Finset Plane) (A B : Assembly.Matrix) (P Q : List Block),
    Layout s A P ∧ Layout t B Q ∧ P.length = m ∧ Q.length = m ∧
    Room P err ∧ Room Q err ∧ hausdorffDist (ink P) (ink Q) = err ∧
      hausdorffDist (↑s : Set Plane) (↑t : Set Plane) = cap (m/2)*err

theorem one_hit : LocalHit 1 := by
  let a : Block := ⟨0,1,one_pos,id,.base⟩
  let b : Block := ⟨(err,0),1,one_pos,id,.base⟩
  have p := Layout.one a
  have q := Layout.one b
  have lp : Room [a] err := by intro c m;obtain rfl := List.mem_singleton.mp m;norm_num [a,err]
  have lq : Room [b] err := by intro c m;obtain rfl := List.mem_singleton.mp m;norm_num [b,err]
  have cost : N (a.base-b.base) = err := by
    norm_num [a,b,N,err]
  have opposite : N (b.base-a.base) = err := by rw [N_sub_comm];exact cost
  have ab : Near [a] [b] err := by
    intro x hx;rw [ink_one] at hx ⊢
    exact moved_part _ _ _ (fun z => by simp [a,b,Block.place]) cost.le hx
  have ba : Near [b] [a] err := by
    intro x hx;rw [ink_one] at hx ⊢
    exact moved_part _ _ _ (fun z => by simp [a,b,Block.place]) opposite.le hx
  have tip : p₀ ∈ Model.six := by simp [Model.six]
  have da : dist (b.place p₀) (a.place p₀) = err := by
    rw [Plane.dist_def];simpa [a,b,Block.place] using opposite
  refine ⟨_,_,_,_,_,_,p,q,rfl,rfl,lp,lq,attain_for p q lp lq (m:=1) rfl rfl ab ba ?_⟩
  exact far_terminal p q (site a tip) (site b tip) lp (by rw [da];norm_num [cap])
    (by rw [da];linarith [err_pos])

theorem add_spine {n m : ℕ} (lo : 1 ≤ n) (hi : n ≤ 4) (slots : 2*n ≤ m)
    (flat : cap (m/2) = cap n) : LocalHit m := by
  by_cases stop : m=2*n
  · subst m
    simpa only [LocalHit,show 2*n/2=n by omega] using attaining n lo hi
  obtain ⟨lay,tubes,cost,x0,y1⟩ := checked n lo hi
  simp only [layoutAudit,auditPair,Bool.and_eq_true] at lay tubes
  obtain ⟨s,A,p,mark,lp⟩ := build_ok n false lay.1
  obtain ⟨t,B,q,joint,lq⟩ := build_ok n true lay.2
  have a := ready lay.1
  have b := ready lay.2
  obtain ⟨L,R,_,_⟩ := chain_data lo hi
  obtain ⟨C,F,plan,num,zero,_,box⟩ := chain_spine (m-2*n-1)
  have grid : ∀ i ∈ C, ∃ j : ℕ, ∃ v ∈ rect 0 0, i=((j:ℤ),2*(j:ℤ))+v := by
    intro i hi
    obtain ⟨r,_,spec⟩ := box i hi
    exact ⟨_,spec⟩
  obtain ⟨s',A',p',old,rl⟩ := extend_layout lo hi L p a plan zero grid
  obtain ⟨t',B',q',prior,rr⟩ := extend_layout lo hi R q b plan zero grid
  have roomL := room_add lp rl
  have roomR := room_add lq rr
  obtain ⟨fwd,bwd⟩ := chain_near lo hi F
  have straight := near_add (compare_sound a b tubes.1) fwd
  have back := near_add (compare_sound b a tubes.2) bwd
  have lengths (u : Bool) (c : Block) : (tree (plans n u) ++ F.map c.after).length=m := by
    rw [List.length_append,List.length_map,cost,num];omega
  refine ⟨_,_,_,_,_,_,p',q',lengths ..,lengths ..,roomL,roomR,
    attain_for p' q' roomL roomR (lengths ..) (lengths ..) straight back ?_⟩
  rw [x0] at mark
  rw [y1] at joint
  rw [flat]
  obtain ⟨dl,du⟩ := drift lo hi
  exact far_terminal p' q' (old mark) (prior joint) roomL dl du

/-- The local coefficient is achieved with exactly m blocks on each side. -/
theorem exact_attaining (m : ℕ) (hm : 1 ≤ m) :
    ∃ (s t : Finset Plane) (A B : Assembly.Matrix) (P Q : List Block),
      Layout s A P ∧ Layout t B Q ∧ P.length=m ∧ Q.length=m ∧
      Room P err ∧ Room Q err ∧ hausdorffDist (ink P) (ink Q) = err ∧
        hausdorffDist (↑s : Set Plane) (↑t : Set Plane) = cap (m/2)*err := by
  by_cases one : m=1
  · subst m;exact one_hit
  by_cases small : m/2 ≤ 4
  · exact add_spine (n:=m/2) (by omega) small (by omega) rfl
  apply add_spine (n:=4) (by omega) le_rfl (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 4 ≤ m/2 by omega)
  rw [hj,add_comm];rfl

end Oct.Example
#print axioms Oct.Example.one_hit
#print axioms Oct.Example.add_spine
#print axioms Oct.Example.exact_attaining
