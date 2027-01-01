import OctLocalJointPrice
import OctLocalClass1
import OctLocalClass2
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace Oct.LocalBound
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Model Oct.Firm
open scoped Classical
local notation "V" => ℝ × ℝ
variable {x y t D M : ℝ}

open Sector
variable {s t' : Finset Plane} {P Q : List Block}
  {a b c d a' b' : Block} {A B : Assembly.Matrix} {i j z : Plane}

/-- A block may be given either of its two model names. -/
theorem relative_class (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (sa : a'.sites = a.sites) (sb : b'.sites = b.sites)
    (tip : i = p₀ ∨ i = p₁ ∨ i = p₂) (link : a'.place p₂ = b'.place i) :
    i = p₀ ∧ ∀ v, b'.orient v = a'.orient (turn v) := by
  have ai := mark_of_tip sa (show p₂ ∈ Model.six by simp [Model.six])
  have bi : a'.place p₂ ∈ b.sites := by
    rw [link]
    apply mark_of_tip sb
    rcases tip with rfl|rfl|rfl <;> simp [Model.six]
  obtain ⟨F,f,_,right⟩ := a'.symmetry.inverse
  obtain ⟨k,e,lt,eq⟩ := (f.comp b'.symmetry).frame
  have rel (v : V) : b'.orient v = a'.orient (spin k (reflect e v)) := by
    rw [← eq,right _]
  have no : ¬ Test i k e := by
    rintro ⟨l,ml,m,mm,d1,d2,u⟩
    have first := contact_of_tip sa ml d1
    have second := contact_of_tip sb mm d2
    rw [← link] at second
    have lower := h.contact_separation ha hb ne ai bi first second
    rw [rel,← a'.symmetry.sub,a'.symmetry.norm] at lower
    linarith
  rcases tip with rfl|rfl|rfl
  · have same := (class0 k e lt).resolve_right no
    exact ⟨rfl,fun v => by rw [rel,same]⟩
  · exact (no (class1 k e lt)).elim
  exact (no (class2 k e lt)).elim

theorem joint_scale (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (sa : a'.sites = a.sites) (sb : b'.sites = b.sites)
    (oriented : ∀ v, b'.orient v = a'.orient (turn v))
    (link : a'.place p₂ = b'.place p₀) : a'.scale = b'.scale := by
  have ai := mark_of_tip sa (show p₂ ∈ Model.six by simp [Model.six])
  have bi := mark_of_tip sb (show p₀ ∈ Model.six by simp [Model.six])
  have v := contact_of_tip sa (by simp [Model.six]) ((dist_comm p₂ p₀).trans d02)
  have w := contact_of_tip sb (by simp [Model.six]) d01
  have close : dist (a'.place p₂) (b'.place p₀) < min a.scale b.scale := by
    rw [link,dist_self]; exact lt_min a.pos b.pos
  have lower := contact_bound h ha hb ne ai bi close v w
  rw [link,dist_self,add_zero,← Block.same_scale sa,← Block.same_scale sb,oriented,
    ← a'.symmetry.scalar,← a'.symmetry.scalar,← a'.symmetry.sub,a'.symmetry.norm] at lower
  apply only_price a'.pos b'.pos
  simpa only [p₀,p₁,p₂,sub_zero,zero_sub] using lower

theorem paired_name (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (sa : a'.sites = a.sites) (z : a'.place p₂ ∈ b.sites) :
    ∃ e : Block, (e = b ∨ e = b.opposite) ∧ a'.place p₂ = e.place p₀ ∧
      (∀ v, e.orient v = a'.orient (turn v)) ∧ a'.scale = e.scale := by
  have name {e : Block} (he : e = b ∨ e = b.opposite) {i : Plane}
      (hi : i=p₀ ∨ i=p₁ ∨ i=p₂) (eq : a'.place p₂ = e.place i) :
      a'.place p₂ = e.place p₀ ∧ (∀ v, e.orient v = a'.orient (turn v)) ∧ a'.scale = e.scale := by
    have same : e.sites = b.sites := he.elim (fun k => k ▸ rfl) (fun k => k.symm ▸ b.opposite_sites)
    obtain ⟨rfl,rel⟩ := relative_class h ha hb ne sa same hi eq
    exact ⟨eq,rel,joint_scale h ha hb ne sa same rel eq⟩
  obtain ⟨i,mi,eq⟩ := mem_image.mp z
  rw [← check_terminals] at mi
  simp only [Model.six,mem_insert,mem_singleton] at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨b,.inl rfl,name (.inl rfl) (.inl rfl) eq.symm⟩
  · exact ⟨b,.inl rfl,name (.inl rfl) (.inr (.inl rfl)) eq.symm⟩
  · exact ⟨b,.inl rfl,name (.inl rfl) (.inr (.inr rfl)) eq.symm⟩
  · exact ⟨b.opposite,.inr rfl,name (.inr rfl) (i:=p₂) (.inr (.inr rfl)) (by rw [b.opp_p2,eq])⟩
  · exact ⟨b.opposite,.inr rfl,name (.inr rfl) (i:=p₁) (.inr (.inl rfl)) (by rw [b.opp_p1,eq])⟩
  exact ⟨b.opposite,.inr rfl,name (.inr rfl) (i:=p₀) (.inl rfl) (by rw [b.opp_p0,eq])⟩

end Oct.LocalBound
