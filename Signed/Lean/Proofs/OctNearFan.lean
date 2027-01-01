import OctOppositeFork

/-! The contact gap for perpendicular arms. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z z' : Plane}
    {d e : ℝ} {v w : V} {F G : V → V} {i j : ℕ}

open Model Degree
local macro "source_eq" : tactic => `(tactic|
  (apply model_source (by assumption)
   intro k hk
   simp only [Model.arms,List.mem_cons,List.not_mem_nil,or_false,
     Prod.mk.injEq] at hk
   rcases hk with ⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩
   all_goals first | exact hk | (obtain h := congrArg (fun l : Plane => l.pt.2) h
                                  ; simp [p₀,p₁,p₂,p₃,p₄,p₅,J₀,J₁,J₂,Model.b,Model.c,Model.w] at h <;> linarith only [r_lo,r_hi,h])))


theorem tip_zero (mx : (a.place p₀,x) ∈ a.rods) : x = a.place J₀ := by source_eq
theorem tip_five (mx : (a.place p₅,x) ∈ a.rods) : x = a.place J₃ := by source_eq

theorem tip_unique (hz : z ∈ a.sites) (hx : (z,x) ∈ a.rods)
    (hy : (z,y) ∈ a.rods) : x=y := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  rw [← check_terminals] at hp
  simp only [Model.six,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (tip_zero hx).trans (tip_zero hy).symm
  · exact (end_one hx).trans (end_one hy).symm
  · exact (mid_two hx).trans (mid_two hy).symm
  · exact (mid_three hx).trans (mid_three hy).symm
  · exact (end_four hx).trans (end_four hy).symm
  · exact (tip_five hx).trans (tip_five hy).symm

theorem tip_fan (hz : z ∈ a.sites) (hx : (z,x) ∈ a.rods) :
    ∃ i, Fan a z i ∧ ∃ d : ℝ, 0 < d ∧ x.pt-z.pt = d • spin i north := by
  obtain ⟨k,f,y,m,t,ht,e⟩ := arms_at a hz
  rw [tip_unique hz hx m]
  exact ⟨k,f,t,ht,e⟩

theorem angle {k : ℕ} (hk : k<8) (eq : dot north (spin k north)=0) :
    k=2 ∨ k=6 := by
  interval_cases k
  · norm_num [spin,north,dot] at eq
  · simp [spin,cw,north,dot,u_pos.ne'] at eq
  · exact .inl rfl
  · rw [show 3=1+2 by rfl,spin_sum,spin_two] at eq
    simp [spin,cw,north,dot,u_pos.ne'] at eq
  · rw [spin_four] at eq
    norm_num [north,dot] at eq
  · rw [show 5=4+1 by rfl,spin_sum,spin_four] at eq
    simp [spin,cw,north,dot,u_pos.ne'] at eq
  · exact .inr rfl
  rw [show 7=4+(1+2) by rfl,spin_sum,spin_four,spin_sum,spin_two] at eq
  simp [spin,cw,north,dot,u_pos.ne'] at eq

theorem facing (hx : Right v) (hy : Degree.Left w) : N (v-spin 2 w) ≤ 15/16 := by
  rw [spin_two,N_as_max,max_le_iff]
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp only [Sector.B,C,Model.b,Model.c,mirrorX,Prod.fst_sub,Prod.snd_sub,q] <;>
    rw [abs_of_neg (by linarith only [r_lo,r_hi]),abs_of_pos (by linarith only [r_lo,r_hi])] <;>
    constructor <;> nlinarith only [r_lo,r_hi,r_sq]

end Oct.Recover
