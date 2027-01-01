import MarkedExpose
import MarkedFanStep

/-!
Every nonconstant linear objective on the developed plane has a marked
maximizer. In particular the full diameter of all labels in the octagonal
metric (and hence the product metric) is bounded by the network minimum.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Lattice
open scoped Classical
variable {V : Type*} [DecidableEq V] {E : Type} [PseudoMetricSpace E]
  {D : Complex V} {p : V → Plane} {f : Plane → E} {α : ℝ} {m : ℕ}
  {A : Finset (Label D)}

theorem marked_max (g : Polygon D) (pos : Positive D p) (rail : Rail f)
    (nn : 0 ≤ α) (count : A.card ≤ m)
    (bad : markedS D p A < α * MST.price (wire D p f) A) (min : ¬ Smaller D p f α m)
    (ne : (vertices D).Nonempty) {u : ℝ × ℝ} (nz : u ≠ 0) :
    ∃ a ∈ A, ∀ i ∈ vertices D, dot u (p i).pt ≤ dot u (p a.val).pt := by
  obtain ⟨q,hq,sector,top⟩ := sector_max p ne nz
  obtain ⟨a,ha,rfl⟩ := sector_marked g pos hq sector rail nn count bad min
  exact ⟨a,ha,top⟩

theorem marked_diameter (g : Polygon D) (pos : Positive D p) (rail : Rail f)
    (nn : 0 ≤ α) (count : A.card ≤ m)
    (bad : markedS D p A < α * MST.price (wire D p f) A) (min : ¬ Smaller D p f α m) :
    ∀ i ∈ vertices D, ∀ j ∈ vertices D, dist (p i) (p j) ≤ markedS D p A := by
  intro i hi j hj
  have non : (vertices D).Nonempty := ⟨_,hi⟩
  obtain ⟨u,bound,eq⟩ := norming ((p i).pt-(p j).pt)
  rw [Plane.dist_def,← eq]
  by_cases z : u=0
  · obtain ⟨K,_,w⟩ := (g.solid p).minimum A
    simp [z,dot]
    exact ((g.solid p).travel.nonneg K).trans_eq w
  obtain ⟨a,ha,top⟩ := marked_max g pos rail nn count bad min non z
  obtain ⟨b,hb,bot⟩ := marked_max g pos rail nn count bad min non (neg_ne_zero.mpr z)
  have lo : dot u (p b.val).pt ≤ dot u (p j).pt := by
    have neg (t : ℝ × ℝ) : dot (-u) t = -dot u t := by simp [dot];ring
    have k := bot j hj
    rwa [neg,neg,neg_le_neg_iff] at k
  have d : dot u ((p i).pt-(p j).pt) ≤ dot u ((p a.val).pt-(p b.val).pt) := by
    rw [dot_sub,dot_sub]
    exact sub_le_sub (top i hi) lo
  exact (d.trans (bound _)).trans ((g.label_chord p a b).trans ((g.solid p).mark_dist A ha hb))

theorem marked_radius (g : Polygon D) (pos : Positive D p) (rail : Rail f)
    (nn : 0 ≤ α) (count : A.card ≤ m)
    (bad : markedS D p A < α * MST.price (wire D p f) A) (min : ¬ Smaller D p f α m) :
    ∀ i ∈ vertices D, ∀ o ∈ A, dist (p i).pt (p o.val).pt ≤ markedS D p A := by
  intro i hi o _
  apply le_trans _ (marked_diameter g pos rail nn count bad min i hi o.val o.property)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Plane.dist_def,N]
  exact le_add_of_nonneg_right (mul_nonneg q_nn
    (le_min (abs_nonneg _) (abs_nonneg _)))

end Oct.Marked
