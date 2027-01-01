import OctNearDiameter
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Oct.NearBlocks
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Direct Oct.Bridge.Rooted
open scoped Classical
variable {s t l r' : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {D R : ℝ}

/-- The same crossing estimate works for sites, entire traces, and any
intermediate representation of each block. -/
def Cloud (U : Block → Set Plane) (P : List Block) (x : Plane) :=
  ∃ c ∈ P, x ∈ U c

def Hit (U : Block → Set Plane) (P : List Block) (x : Plane) (R T : ℝ) :=
  ∃ c ∈ P, R < c.scale ∧ ∃ w ∈ U c, dist x w ≤ T

variable {U : Block → Set Plane} {T : ℝ}

theorem cloud_of_site (h : Branches s P) (sub : ∀ b, (↑b.sites : Set Plane) ⊆ U b)
    (hx : x ∈ s) : Cloud U P x := by
  obtain ⟨b,hb,xb⟩ := (h.cover x).mp hx
  exact ⟨b,hb,sub b xb⟩

theorem cloud_append : Cloud U (P++Q) x ↔ Cloud U P x ∨ Cloud U Q x := by
  simp only [Cloud,List.mem_append,or_and_right,exists_or]

theorem Hit.mono (h : Hit U P x R T) {W : ℝ} (sub : ∀ b ∈ P, b ∈ Q) (le : T ≤ W) :
    Hit U Q x R W := by
  obtain ⟨b,p,u,w,v,k⟩ := h
  exact ⟨b,sub b p,u,w,v,k.trans le⟩

theorem Hit.pre (h : Hit U P y R T) {W : ℝ} (d : dist x y ≤ W) :
    Hit U P x R (W+T) := by
  obtain ⟨b,p,u,w,v,k⟩ := h
  exact ⟨b,p,u,w,v,(dist_triangle _ y _).trans (add_le_add d k)⟩

def Crosses (U : Block → Set Plane) (P : List Block) (R : ℝ) :=
  ∀ x, Cloud U P x → ∀ y, Cloud U P y →
    dist x y ≤ 4*(P.length : ℝ)*R ∨ Hit U P x R (4*(P.length : ℝ)*R)

private theorem bridge {v : Plane} (p : Crosses U P R) (q : Crosses U Q R)
    (pv : Cloud U P v) (qv : Cloud U Q v) (hx : Cloud U P x) (hy : Cloud U Q y) (hr : 0 ≤ R) :
    dist x y ≤ 4*((P.length : ℝ)+Q.length)*R ∨
    Hit U (P++Q) x R (4*((P.length : ℝ)+Q.length)*R) := by
  rcases p x hx v pv with d|h
  · rcases q v qv y hy with e|h
    · left; linarith only [d,e,dist_triangle x v y]
    exact .inr ((h.pre d).mono (fun _ i => List.mem_append.mpr (.inr i)) (by linarith))
  right
  exact h.mono (fun _ i => List.mem_append.mpr (.inl i))
    (by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q.length) hr])

theorem cross_bound (p : Branches s P) (hr : 0 ≤ R)
    (sub : ∀ b, (↑b.sites : Set Plane) ⊆ U b)
    (small : ∀ b, ∀ x ∈ U b, ∀ y ∈ U b, dist x y ≤ 4*b.scale) : Crosses U P R := by
  induction p with
  | one b =>
    intro x cx y cy
    simp only [Cloud,List.mem_singleton,exists_eq_left] at cx cy
    by_cases lt : R < b.scale
    · right
      exact ⟨b,by simp,lt,x,cx,by rw [dist_self]; positivity⟩
    left
    simp only [List.length_singleton,Nat.cast_one,mul_one]
    exact (small b x cx y cy).trans (by linarith)
  | @glue s l r' v P Q d pl qr ip iq =>
    intro x hx y hy
    rw [List.length_append,Nat.cast_add]
    have pv := cloud_of_site pl sub d.both.1
    have qv := cloud_of_site qr sub d.both.2
    have lp : 4*(P.length : ℝ)*R ≤ 4*((P.length : ℝ)+Q.length)*R := by
      linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q.length) hr]
    have lq : 4*(Q.length : ℝ)*R ≤ 4*((P.length : ℝ)+Q.length)*R := by
      linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) P.length) hr]
    rcases cloud_append.mp hx with xp|xq <;> rcases cloud_append.mp hy with yp|yq
    · rcases ip x xp y yp with step|h
      · exact .inl (step.trans lp)
      exact .inr (h.mono (fun _ i => List.mem_append.mpr (.inl i)) lp)
    · exact bridge ip iq pv qv xp yq hr
    · rcases bridge iq ip qv pv xq yp hr with step|h
      · exact .inl (by rwa [add_comm (P.length : ℝ)])
      exact .inr (h.mono (fun _ i => List.mem_append.mpr (List.mem_append.mp i).symm)
        (by rw [add_comm (P.length : ℝ)]))
    rcases iq x xq y yq with step|h
    · exact .inl (step.trans lq)
    exact .inr (h.mono (fun _ i => List.mem_append.mpr (.inr i)) lq)

theorem ink_cloud : x ∈ ink P ↔ Cloud part P x := by
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨b,hb,eb⟩ := List.mem_flatMap.mp he
    exact ⟨b,hb,e,eb,h⟩
  rintro ⟨b,hb,v⟩
  exact part_in hb v

theorem site_exists (b : Block) : b.sites.Nonempty := by
  have two := Images.two (.one b)
  exact Finset.card_pos.mp (by omega)

theorem seek (p : Branches s P) (hr : 0 ≤ R)
    (sub : ∀ b, (↑b.sites : Set Plane) ⊆ U b)
    (small : ∀ b, ∀ x ∈ U b, ∀ y ∈ U b, dist x y ≤ 4*b.scale)
    (large : ∃ a ∈ P, R < a.scale) (hx : Cloud U P x) : Hit U P x R (4*(P.length : ℝ)*R) := by
  obtain ⟨b,mb,big⟩ := large
  obtain ⟨y,hy⟩ := site_exists b
  rcases cross_bound p hr sub small x hx y ⟨b,mb,sub b hy⟩ with d|h
  · exact ⟨b,mb,big,y,sub b hy,d⟩
  exact h

end Oct.NearBlocks
#print axioms Oct.NearBlocks.seek
