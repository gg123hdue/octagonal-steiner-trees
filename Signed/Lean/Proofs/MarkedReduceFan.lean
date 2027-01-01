import MarkedRetain
import MarkedKeep

/-! Iterated seam reduction after fan deletion. No convexity
hypothesis is imposed on the retained outside components. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Smooth Oct.Margin
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {A : Tree M J} {p : V → XY} {q : V} {t : ℝ} {l : M ⊕ J → ℝ}

theorem ready_trim (D : Complex V) {a b : V} (g : Polygon D) (pos : Positive D (dev p))
    (r : Ray D (dev p) q a b) (rim : Rim D {q,a}) (many : 2 ≤ Fintype.card M)
    (gap : Gap (Fintype.card M)) : Ready A (trim D q) p t l := by
  obtain ⟨L,R,k⟩ := g.fork r.face rim
  obtain ⟨qa,qb,ab⟩ := turn_ne (dev p) r.area
  rw [k.trim_eq qa qb]
  have s := k.right.piece (by simp [ab]) k.sub.2 (pos.valid g)
  obtain ⟨h1,h2⟩ := k.right.both
  have solid := h1.solid h2 s.solid
  have base : Ready A (insert {a,b} R) p t l :=
    Ready.cover h1 h2 s.solid (s.ready many gap)
  by_cases n : L=∅
  · rw [n,show trim (∅ : Complex V) q = ∅ by simp [trim],empty_union]
    exact base
  obtain ⟨gl,pl,rim',c,u⟩ := k.tail g r pos n
  have lower := (trim_cases L gl pl u rim' (f:=id) (m:=0) alpha_pos.le).1
  have seam := k.trim_seam (dev p) qb n
  have margin : Gap (Fintype.card (Option M)-1) := by simpa using gap
  exact seam.ready many
    (Tested.reserve (tested_trim gl pl u rim') lower margin)
    (Tested.reserve (Tested.cover s.tested s.solid h1 h2) solid margin)
    (ready_trim L gl pl u rim' many gap) base
termination_by (vertices D).card
decreasing_by exact k.smaller_left ab

variable {D B : Complex V} {a : Option M → Label D} {b : Option M → Label B}

def Reduced (A : Tree M J) (D : Complex V) (a : Option M → Label D) (p : V → XY)
    (t : ℝ) (l : M ⊕ J → ℝ) : Prop :=
  ∃ B, (vertices B).card < (vertices D).card ∧ Polygon B ∧ Valid B (dev p) ∧
    ∃ b, Earned A B b p t l ∧ Tracks D B p a b

theorem Retain.reduce (r : Retain A B b p t l)
    (lt : (vertices B).card < (vertices D).card) (tr : Tracks D B p a b) :
    Reduced A D a p t l := by
  obtain ⟨C,h,g,v,c,d,w⟩ := r
  exact ⟨C,(card_le_card h).trans_lt lt,g,v,c,d,tr.trans w⟩

theorem Thread.earned (w : Thread D B p) (d : Earned A D a p t l) :
    Earned A B (rename w.same.boundary.same ∘ a) p t l := by
  obtain ⟨f,u⟩ := d.witness
  refine ⟨w.carry u,d.lo,d.hi,d.nonneg,d.one,?_⟩
  have labels : stamp (rename w.same.boundary.same ∘ a) =
      (stamp a).image (rename w.same.boundary.same) := (image_image ..).symm
  rw [labels]
  have val := w.same.comparison rail_id (stamp a)
  exact d.value.trans_eq (congrArg (alpha * ·) val.symm)

theorem Reduced.back (r : Reduced A B b p t l)
    (le : (vertices B).card ≤ (vertices D).card) (tr : Tracks D B p a b) :
    Reduced A D a p t l := by
  obtain ⟨C,h,g,v,c,d,w⟩ := r
  exact ⟨C,h.trans_le le,g,v,c,d,tr.trans w⟩

end Oct.Marked
