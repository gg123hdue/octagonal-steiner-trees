import OctRecoverVertex
import OctOppositeArmModel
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
def hub (a : Block) (x : Plane) := x = a.place J₀ ∨ x = a.place J₁ ∨ x = a.place J₂ ∨ x = a.place J₃
def Hub (P : List Block) (x : Plane) := ∃ a ∈ P, hub a x

theorem model_edges (m : (x,y) ∈ a.rods) :
    (x = a.place p₀ ∧ y = a.place J₀) ∨ (x = a.place p₁ ∧ y = a.place J₀) ∨
    (x = a.place p₂ ∧ y = a.place J₁) ∨ (x = a.place p₃ ∧ y = a.place J₂) ∨
    (x = a.place p₄ ∧ y = a.place J₃) ∨ (x = a.place p₅ ∧ y = a.place J₃) ∨
    (x = a.place J₀ ∧ y = a.place J₁) ∨ (x = a.place J₁ ∧ y = a.place J₂) ∨
    (x = a.place J₂ ∧ y = a.place J₃) := by
  obtain ⟨e,he,eq⟩ := List.mem_map.mp m
  rw [← check_arms] at he
  simp only [Model.arms,List.mem_cons,List.not_mem_nil,or_false] at he
  change (a.place e.1,a.place e.2) = (x,y) at eq
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Prod.mk.injEq] at eq <;> grind

theorem hub.free (m : hub a x) : x ∉ a.sites := by
  intro u
  obtain ⟨z,hz,rfl⟩ := mem_image.mp u
  rw [← check_terminals] at hz
  simp only [Model.six,mem_insert,mem_singleton] at hz
  simp only [hub,a.inj.eq_iff] at m
  rcases m with rfl|rfl|rfl|rfl <;> rcases hz with e|e|e|e|e|e
  all_goals
    have g := congrArg (fun i : Plane => i.pt.2) e
    simp [p₀,p₁,p₂,p₃,p₄,p₅,J₀,J₁,J₂,J₃,Model.b,Model.c,Model.w] at g
  all_goals linarith only [r_lo,r_hi,g]

theorem edges_at (m : Link a x y) : hub a x ∨ (x ∈ a.sites ∧ (x,y) ∈ a.rods ∧ hub a y) := by
  have all (x y : Plane) (v : (x,y) ∈ a.rods) : (hub a x ∨ x ∈ a.sites) ∧ hub a y := by
    have marks (i : Plane) (hi : i ∈ Model.six) : a.place i ∈ a.sites :=
      mem_image.mpr ⟨_,check_terminals ▸ hi,rfl⟩
    have t0 := marks p₀ (by simp [Model.six])
    have t1 := marks p₁ (by simp [Model.six])
    have t2 := marks p₂ (by simp [Model.six])
    have t3 := marks p₃ (by simp [Model.six])
    have t4 := marks p₄ (by simp [Model.six])
    have t5 := marks p₅ (by simp [Model.six])
    have q := model_edges v
    unfold hub;grind
  rcases m with v|v
  · exact (all _ _ v).1.imp_right (fun e => ⟨e,v,(all _ _ v).2⟩)
  exact .inl (all _ _ v).2

theorem Link.here (m : Link a x y) : x ∈ part a := by
  rcases m with u|u
  · exact ⟨_,u,Plane.chords.left _ _⟩
  exact ⟨_,u,Plane.chords.right _ _⟩

theorem common_site (p : Layout s A P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) (v : x ∈ part a) (w : x ∈ part b) : x ∈ s := by
  induction p with
  | one c => simp only [List.mem_singleton] at ha hb;exact (ne (ha.trans hb.symm)).elim
  | join div e f test i j =>
    have sep := glue (.join div e f test) e f div.both.1 div.both.2
    have split {X Y : List Block} {v : Plane} (eq : ink X ∩ ink Y = {v}) (m : a ∈ X) (n : b ∈ Y)
        (w : x ∈ part a) (z : x ∈ part b) : x = v := by
      have r : x ∈ ink X ∩ ink Y := ⟨part_in m w,part_in n z⟩
      rw [eq] at r;exact Set.mem_singleton_iff.mp r
    rcases List.mem_append.mp ha with m|m <;> rcases List.mem_append.mp hb with n|n
    · exact div.lc (i m n)
    · have hit := split sep m n v w
      exact hit.symm ▸ div.lc div.both.1
    · have hit := split (Set.inter_comm _ _ |>.trans sep) m n v w
      exact hit.symm ▸ div.lc div.both.1
    exact div.rc (j m n)

theorem hub.unique (p : Layout s A P) (ha : a ∈ P) (j : hub a x) (hit : x ∈ part a)
    (hb : b ∈ P) (hit' : x ∈ part b) : a = b := by
  by_contra bad
  exact j.free (marks p ha (common_site p ha hb bad hit hit') hit)

theorem short_set (m : x ∈ a.sites) : ∃ y, (x,y) ∈ a.rods := by
  obtain ⟨_,_,y,h,_⟩ := Degree.arms_at a m
  exact ⟨_,h⟩

theorem only_tip (m : x ∈ a.sites) (e : Link a x y) (f : Link a x z) : y = z := by
  have ew := ((edges_at e).resolve_left (fun h => h.free m)).2.1
  have fw := ((edges_at f).resolve_left (fun h => h.free m)).2.1
  obtain ⟨p,hp,rfl⟩ := mem_image.mp m
  rw [← check_terminals] at hp
  simp only [Model.six,mem_insert,mem_singleton] at hp
  have single (i j : Plane) (h : ∀ k, (i,k) ∈ Model.arms → k = j)
      (e : a.place i = a.place p) : y = z := by
    rw [← e] at ew fw
    exact (model_source ew h).trans (model_source fw h).symm
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · refine single p₀ J₀ ?_ rfl
    intro k hk
    simp only [Model.arms,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hk
    rcases hk with ⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩
    all_goals first | exact hk | (have p := congrArg (fun i : Plane => i.pt.2) h
                                  ; simp [p₀,p₂,p₃,p₄,p₅,J₀,J₁,J₂,Model.b,Model.c,Model.w] at p)
    all_goals linarith only [r_lo,r_hi,p]
  · exact (end_one ew).trans (end_one fw).symm
  · exact (mid_two ew).trans (mid_two fw).symm
  · exact (mid_three ew).trans (mid_three fw).symm
  · exact (end_four ew).trans (end_four fw).symm
  apply single p₅ J₃ _ rfl
  intro k hk
  simp only [Model.arms,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hk
  rcases hk with ⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk⟩
  all_goals first | exact hk | (have p := congrArg (fun i : Plane => i.pt.2) h
                                ; simp [p₀,p₁,p₂,p₃,p₅,J₀,J₁,Model.b,Model.c,Model.w] at p <;> linarith only [r_lo,r_hi,p])

end Oct.Recover
#print axioms Oct.Recover.common_site
#print axioms Oct.Recover.only_tip
