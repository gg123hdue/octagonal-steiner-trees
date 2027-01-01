import OctNearOrdinary

/-! A small discrete angular test. Except for the half-turn, a
pair of ordinary frames exhibits contacts at distance at most 15/16. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z z' : Plane}
    {d e : ℝ} {v w : V} {F G : V → V} {i j : ℕ}

private theorem box (x : V) (h : |x.1| ≤ 1/2) (k : |x.2| ≤ 1/2) :
    N x ≤ 15/16 := by
  have n : 0 ≤ q := by unfold q;linarith only [r_lo]
  rw [N_as_max,max_le_iff]
  have q1 : q ≤ 1/2 := by unfold q; linarith only [r_hi]
  constructor <;> linarith only [h,k,q1,
    mul_le_mul_of_nonneg_left h n,mul_le_mul_of_nonneg_left k n]

private theorem slim (x : V) (h : |x.1| ≤ 3/4) (k : x.2 = 0) :
    N x ≤ 15/16 := by
  rw [N,k,abs_zero,max_eq_left (abs_nonneg _),min_eq_right (abs_nonneg _)]
  linarith only [h]

private theorem quarter (x : V) : spin 3 x = cw (x.2,-x.1) := by
  rw [show 3=1+2 by rfl,spin_sum,spin_two]
  rfl

private theorem small_frame (k : ℕ) (l : Bool) (lt : k < 8) :
    (∀ p : V, spin k (reflect l p) = -p) ∨
    ∃ x ∈ probes, ∃ y ∈ probes, N (x-spin k (reflect l y)) ≤ 15/16 := by
  cases l <;> interval_cases k
  · refine .inr ⟨Model.c,by simp [probes],Model.c,by simp [probes],?_⟩
    apply box <;>
      simp [spin,reflect,Model.c]

  · refine .inr ⟨-Model.b,by simp [probes],-Model.b,by simp [probes],?_⟩
    apply box <;>
      simp [spin,reflect,cw,u,Model.b,abs_le] <;>
      (repeat' apply And.intro) <;> linarith only [r_lo,r_hi,r_sq]
  · refine .inr ⟨Model.c,by simp [probes],-Model.b,by simp [probes],?_⟩
    rw [spin_two]
    apply box <;>
      simp [reflect,Model.c,Model.b,abs_le] <;>
      (repeat' apply And.intro) <;> linarith only [r_lo,r_hi,r_sq]
  · refine .inr ⟨Model.c,by simp [probes],-Model.b,by simp [probes],?_⟩
    rw [quarter]
    apply box <;>
      simp [reflect,cw,u,Model.c,Model.b,abs_le] <;>
      (repeat' apply And.intro) <;> linarith only [r_lo,r_hi,r_sq]
  · left; intro p; exact spin_four p
  · refine .inr ⟨-Model.b,by simp [probes],Model.c,by simp [probes],?_⟩
    rw [show 5=4+1 by rfl,spin_sum,spin_four]
    apply box <;>
      simp [spin,reflect,cw,u,Model.c,Model.b,abs_le] <;>
      (repeat' apply And.intro) <;> linarith only [r_lo,r_hi,r_sq]
  · refine .inr ⟨-Model.b,by simp [probes],Model.c,by simp [probes],?_⟩
    rw [show 6=4+2 by rfl,spin_sum,spin_four,spin_two]
    apply box <;>
      simp [reflect,Model.c,Model.b,abs_le] <;>
      (repeat' apply And.intro) <;> linarith only [r_lo,r_hi,r_sq]
  · refine .inr ⟨-Model.b,by simp [probes],-Model.b,by simp [probes],?_⟩
    rw [show 7=4+3 by rfl,spin_sum,spin_four,quarter]
    apply slim <;>
      simp [reflect,cw,u,Model.b,abs_le] <;>
      (repeat' apply And.intro) <;> linarith only [r_lo,r_hi,r_sq]
  · refine .inr ⟨Model.c,by simp [probes],Model.c,by simp [probes],?_⟩
    apply box <;>
      simp [spin,reflect,mirror,Model.c,abs_le] <;>
      (repeat' apply And.intro) <;> linarith only [r_lo,r_hi,r_sq]
  · refine .inr ⟨Model.c,by simp [probes],Model.c,by simp [probes],?_⟩
    apply box <;>
      simp [spin,reflect,mirror,cw,u,Model.c,abs_le] <;>
      (repeat' apply And.intro) <;> linarith only [r_lo,r_hi,r_sq]
  · refine .inr ⟨-Model.b,by simp [probes],-Model.b,by simp [probes],?_⟩
    rw [spin_two]
    apply slim <;>
      simp [reflect,mirror,Model.b,abs_le]
    (repeat' apply And.intro) <;> linarith only [r_lo,r_hi,r_sq]
  · refine .inr ⟨-Model.b,by simp [probes],-Model.b,by simp [probes],?_⟩
    rw [quarter]
    apply box <;>
      simp [reflect,mirror,cw,u,Model.b,abs_le] <;>
      (repeat' apply And.intro) <;> linarith only [r_lo,r_hi,r_sq]
  · refine .inr ⟨-Model.b,by simp [probes],-Model.b,by simp [probes],?_⟩
    rw [spin_four]
    apply box <;>
      simp [reflect,mirror,Model.b]

  · refine .inr ⟨Model.c,by simp [probes],-Model.b,by simp [probes],?_⟩
    rw [show 5=4+1 by rfl,spin_sum,spin_four]
    apply box <;>
      simp [spin,reflect,mirror,cw,u,Model.c,Model.b,abs_le] <;>
      (repeat' apply And.intro) <;> linarith only [r_lo,r_hi,r_sq]
  · refine .inr ⟨Model.c,by simp [probes],-Model.b,by simp [probes],?_⟩
    rw [show 6=4+2 by rfl,spin_sum,spin_four,spin_two]
    apply box <;>
      simp [reflect,mirror,Model.c,Model.b,abs_le] <;>
      (repeat' apply And.intro) <;> linarith only [r_lo,r_hi,r_sq]
  · refine .inr ⟨Model.c,by simp [probes],Model.c-Model.b,by simp [probes],?_⟩
    rw [show 7=4+3 by rfl,spin_sum,spin_four,quarter]
    apply box <;>
      simp [reflect,mirror,cw,u,Model.c,Model.b,abs_le] <;>
      (repeat' apply And.intro) <;> linarith only [r_lo,r_hi,r_sq]

theorem near_frames (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (da : Facing a z x F) (db : Facing b z' y G)
    (near : 16*dist z z' < min a.scale b.scale) : ∀ v, G v = -F v := by
  obtain ⟨f,m,_,rf⟩ := da.move.inverse
  obtain ⟨k,e,lt,eq⟩ := (m.comp db.move).frame
  have rel (v : V) : G v = F (spin k (reflect e v)) := by
    rw [← eq,rf _]
  rcases small_frame k e lt with b|⟨u,hu,w,hw,cl⟩
  · intro p;rw [rel,b,da.move.neg]
  apply False.elim
  apply near.not_ge
  apply contact_apart h ha hb ne da.site db.site (da.cover u hu) (db.cover w hw)
  rwa [rel,← da.move.sub,da.move.norm]

end Oct.Recover

#print axioms Oct.Recover.near_frames
