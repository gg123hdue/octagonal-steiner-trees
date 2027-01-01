import MarkedWeld

/-!
Complete boundary and internal degeneracy reduction for marked violations.
A boundary contraction may leave a redundant segment, which is explicitly
removed using mutual face covers. Only the two-label case must still be
tested against the chosen comparison constant.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical

variable {V E : Type*} [DecidableEq V] [PseudoMetricSpace E]
  {D L R : Complex V} {p : V → Plane} {i j v : V} {α : ℝ} {m : ℕ} {f : Plane → E}

omit [DecidableEq V] in
theorem covers_self (D : Complex V) : Covers D D :=
  fun a ha => ⟨_,ha,Subset.refl a⟩

namespace Weld

theorem image_disk (h : Weld D p i j v L R) :
    relabel D (fuse i j) = insert ({i,v} : Finset V) (L ∪ relabel R (fuse i j)) := by
  have keep : relabel L (fuse i j) = L := by
    unfold relabel
    have eq : Set.EqOn (fun a : Finset V => a.image (fuse i j)) id (↑L) :=
      fun _ ha => fuse_on (fun k => h.left_miss (in_vertices ha k)) i
    rw [image_congr eq,image_id]
  have eq : (tri i j v).image (fuse i j) = {i,v} := by
    simp [tri,fuse,h.ne.1,h.ne.2.2.symm]
  rw [h.fork.cover,relabel,image_insert,image_union,eq]
  change insert _ (relabel L (fuse i j) ∪ _) = _
  rw [keep]; rfl

theorem reduced (h : Weld D p i j v L R) (ok : Valid D p) :
    ∃ C : Complex V, Piece C p ∧ Covers C (relabel D (fuse i j)) ∧
      Covers (relabel D (fuse i j)) C := by
  rw [h.image_disk]
  by_cases ne : L≠∅ ∨ R≠∅
  · obtain ⟨d,a,ha,k⟩ := h.joined_disk ne
    refine ⟨_,Or.inl ⟨d,h.valid ok⟩,?_,?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl|s
      · exact ⟨a,ha,k⟩
      · exact ⟨b,s,Subset.refl _⟩
    · exact fun b hb => ⟨_,mem_insert_of_mem hb,Subset.refl b⟩
  · push Not at ne
    rcases ne with ⟨rfl,rfl⟩
    have eq : (∅ : Complex V) ∪ relabel ∅ (fuse i j) = ∅ := by simp [relabel]
    rw [eq]
    exact ⟨_,Or.inr ⟨_,by simp [h.ne.2.1],rfl⟩,covers_self _,covers_self _⟩

theorem count (h : Weld D p i j v L R) :
    (vertices (relabel D (fuse i j))).card < (vertices D).card := by
  rw [vertices_relabel]
  apply lt_of_le_of_ne card_image_le
  intro eq
  have inj := card_image_iff.mp eq
  have hi : i ∈ vertices D := in_vertices h.face (by simp [tri])
  have hj : j ∈ vertices D := in_vertices h.face (by simp [tri])
  exact h.ne.1 (inj hi hj (by simp [fuse,h.ne.1]))

theorem smaller (h : Weld D p i j v L R) (ok : Valid D p)
    (nn : 0 ≤ α) (bad : Violation D p f α m) : Smaller D p f α m := by
  obtain ⟨C,part,a,b⟩ := h.reduced ok
  have g := b.solid a part.solid
  have down := h.collapse g nn bad
  exact ⟨C,part,lt_of_le_of_lt (card_le_card b.vert) h.count,a.violation b g nn down⟩

end Weld

theorem zero_smaller (g : Polygon D) (ok : Valid D p)
    (nn : 0 ≤ α) (bad : Violation D p f α m) (z : ZeroSide D p) : Smaller D p f α m := by
  rcases zero_internal g ok nn bad z with ⟨i,j,v,h,r,eq⟩|s
  · obtain ⟨L,R,fork⟩ := g.fork h r
    exact (Weld.mk g fork eq).smaller ok nn bad
  · exact s

theorem Smaller.same {B : Complex V} (h : Smaller B p f α m) (eq : vertices D=vertices B) :
    Smaller D p f α m := by
  obtain ⟨C,g,c,b⟩ := h
  exact ⟨C,g,by rw [eq];exact c,b⟩

/-- A positive representative at the minimum number of labels. The
minimality comparison includes a single segment as a limiting piece. -/
theorem minimal_positive {E : Type} [PseudoMetricSpace E] {f : Plane → E}
    (rail : Rail f) (nn : 0 ≤ α) (g : Polygon D) (ok : Valid D p)
    (bad : Violation D p f α m) (min : ¬ Smaller D p f α m) :
    ∃ B : Complex V, SameDisk D B p ∧ Positive B p ∧ Violation B p f α m := by
  obtain ⟨B,s,v,q⟩ := normal_form g ok
  have w := s.violation rail bad
  rcases q with pos|z|⟨_,flat⟩
  · exact ⟨B,s,pos,w⟩
  · exact (min ((zero_smaller s.disk v nn w z).same s.boundary.same)).elim
  · exact (min ((flat_smaller s.disk v nn w flat).same s.boundary.same)).elim

end Oct.Marked
