import OctLatticeSupportJoint
import OctSymmetry

/-! Relative placement of two oblique terminal arms. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z : Plane}
    {d e : ℝ} {v w : V} {F G : V → V}

def Ordinary (a : Block) (z : Plane) : Prop :=
  z = a.place Model.p₁ ∨ z = a.place Model.p₂ ∨
  z = a.place Model.p₃ ∨ z = a.place Model.p₄

def sw : V := (-u,-u)

structure Data (a : Block) (z : Plane) (v : V) (d : ℝ) (F : V → V) : Prop where
  move : Move F
  site : z ∈ a.sites
  dir : F sw = v
  side : a.Contact z (F Model.c)
  last : a.Contact z (F (-Model.b))
  middle : d = a.scale/2 ∨ a.Contact z (F (-Model.c))

open Model
theorem model_source {i j : Plane} {y : Plane} (m : (a.place i,y) ∈ a.rods)
    (test : ∀ k, (i,k) ∈ Model.arms → k = j) : y = a.place j := by
  obtain ⟨⟨l,p⟩,h,eq⟩ := List.mem_map.mp m
  change (a.place l,a.place p) = _ at eq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
  have := a.inj h₁
  subst l
  rw [← check_arms] at h
  rw [← h₂,test _ h]

local macro "source_eq" : tactic => `(tactic|
  (apply model_source (by assumption)
   intro k hk
   simp only [Model.arms,List.mem_cons,List.not_mem_nil,or_false,
     Prod.mk.injEq] at hk
   rcases hk with ⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩
   all_goals first | exact hk | (obtain h := congrArg (fun l : Plane => l.pt.2) h
                                  ; simp [p₀,p₁,p₂,p₃,p₄,p₅,J₀,J₁,J₂,Model.b,Model.c,Model.w] at h <;> linarith only [r_lo,r_hi,h])))

theorem end_one (mx : (a.place p₁,x) ∈ a.rods) : x = a.place J₀ := by source_eq
theorem mid_two (mx : (a.place p₂,x) ∈ a.rods) : x = a.place J₁ := by source_eq
theorem mid_three (mx : (a.place p₃,x) ∈ a.rods) : x = a.place J₂ := by source_eq
theorem end_four (mx : (a.place p₄,x) ∈ a.rods) : x = a.place J₃ := by source_eq

end Oct.Recover
