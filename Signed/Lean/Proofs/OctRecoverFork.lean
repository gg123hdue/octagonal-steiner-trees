import OctRecoverHub

/-! A junction is intrinsically visible, since a marked point can only
carry two different inward arms. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

open Oct.Model

theorem go_unique (nd : N d = 1) (nf : N f = 1) (hl : 0 < l) (hk : 0 < k)
    (eq : go x d l = go x f k) : d = f ∧ l = k := by
  have u := go_dist x nd hl.le
  rw [eq,go_dist x nf hk.le] at u
  subst k
  have w := congrArg (fun z : Plane => z.pt - x.pt) eq
  simp only [go_sub] at w
  exact ⟨smul_right_injective _ hl.ne' w,rfl⟩

theorem hub_of_three (h : Layout s A P) (nd : N d = 1) (nf : N f = 1) (ng : N g = 1)
    (df : d ≠ f) (dg : d ≠ g) (fg : f ≠ g) (np : d ≠ -f)
    (sd : Seen P x d) (sf : Seen P x f) (sg : Seen P x g) : Hub P x := by
  have v := fork_vertex h sd sf nd nf df np
  obtain ⟨i,hi,a,ha,e⟩ := sd.shot h v nd
  obtain ⟨j,hj,b,hb,w⟩ := sf.shot h v nf
  obtain ⟨k,hk,c,hc,u⟩ := sg.shot h v ng
  rcases edges_at e with z|⟨z,_,_⟩
  · exact ⟨a,ha,z⟩
  rcases edges_at w with t|⟨t,_,_⟩
  · exact ⟨b,hb,t⟩
  rcases edges_at u with m|⟨m,_,_⟩
  · exact ⟨c,hc,m⟩
  rcases h.incidence.no_three ha hb hc z t m with rfl|rfl|rfl
  · exact (df (go_unique nd nf hi hj (only_tip z e w)).1).elim
  · exact (dg (go_unique nd ng hi hk (only_tip z e u)).1).elim
  exact (fg (go_unique nf ng hj hk (only_tip t w u)).1).elim

theorem hub_range {p i j k : Plane} (test : ∀ v, (p,v) ∈ Model.arms ∨ (v,p) ∈ Model.arms → v=i ∨ v=j ∨ v=k)
    (e : Link a (a.place p) y) : y=a.place i ∨ y=a.place j ∨ y=a.place k := by
  have source : ∃ v, ((p,v) ∈ Model.arms ∨ (v,p) ∈ Model.arms) ∧ a.place v = y := by
    rcases e with r|r
    · obtain ⟨⟨q,v⟩,h,eq⟩ := List.mem_map.mp r
      change (a.place q,a.place v) = _ at eq
      obtain ⟨l,r2⟩ := Prod.mk.inj eq
      obtain rfl := a.inj l
      rw [← check_arms] at h
      exact ⟨v,.inl h,r2⟩
    obtain ⟨⟨v,q⟩,h,eq⟩ := List.mem_map.mp r
    change (a.place v,a.place q) = _ at eq
    obtain ⟨l,r⟩ := Prod.mk.inj eq
    obtain rfl := a.inj r
    rw [← check_arms] at h
    exact ⟨v,.inr h,l⟩
  obtain ⟨v,h,rfl⟩ := source
  rcases test _ h with rfl|rfl|rfl <;> simp

def Table (p i j k : Plane) := ∀ v, (p,v) ∈ Model.arms ∨ (v,p) ∈ Model.arms → v=i ∨ v=j ∨ v=k
theorem tables : Table J₀ p₀ J₁ p₁ ∧ Table J₁ J₂ J₀ p₂ ∧ Table J₂ J₁ J₃ p₃ ∧ Table J₃ p₅ J₂ p₄ := by
  have avoid (a : Block) {p : Plane} (j : hub a (a.place p)) :
      p ≠ p₀ ∧ p ≠ p₁ ∧ p ≠ p₂ ∧ p ≠ p₃ ∧ p ≠ p₄ ∧ p ≠ p₅ := by
    have miss : p ∉ Model.six := fun m => j.free (mem_image_of_mem _ (check_terminals ▸ m))
    simpa [Model.six] using miss
  let a : Block := ⟨0,1,one_pos,id,.base⟩
  have a0 := avoid a (p:=J₀) (.inl rfl)
  have a1 := avoid a (p:=J₁) (.inr (.inl rfl))
  have a2 := avoid a (p:=J₂) (.inr (.inr (.inl rfl)))
  have a3 := avoid a (p:=J₃) (.inr (.inr (.inr rfl)))
  have n01 : J₀ ≠ J₁ := by
    intro e;have g := congrArg (fun x : Plane => x.pt.2) e
    simp [J₀,J₁,Model.w] at g;linarith only [r_lo,r_hi,g]
  have n02 : J₀ ≠ J₂ := by
    intro e;have g := congrArg (fun x : Plane => x.pt.2) e
    simp [J₀,J₁,J₂,Model.w] at g;linarith only [r_lo,r_hi,g]
  have n03 : J₀ ≠ J₃ := by
    intro e;have g := congrArg (fun x : Plane => x.pt.2) e
    simp [J₀,J₁,J₂,J₃,Model.w] at g;linarith only [r_lo,r_hi,g]
  have n12 : J₁ ≠ J₂ := by
    intro e;have g := congrArg (fun x : Plane => x.pt.2) e
    simp [J₀,J₁,J₂,Model.w] at g
  have n13 : J₁ ≠ J₃ := by
    intro e;have g := congrArg (fun x : Plane => x.pt.2) e
    simp [J₀,J₁,J₂,J₃,Model.w] at g;linarith only [r_lo,r_hi,g]
  have n23 : J₂ ≠ J₃ := by
    intro e;have g := congrArg (fun x : Plane => x.pt.2) e
    simp [J₀,J₁,J₂,J₃,Model.w] at g;linarith only [r_lo,r_hi,g]
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro v m
    simp only [Model.arms,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    grind
end Oct.Recover
#print axioms Oct.Recover.tables
#print axioms Oct.Recover.hub_of_three
