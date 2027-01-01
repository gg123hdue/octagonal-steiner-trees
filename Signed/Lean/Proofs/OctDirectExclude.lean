import OctDirectReplace

/-! A four-star in a pruned lexicographic minimum has only marked neighbours. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Marked Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K L : Net}

open Oct.Motion.PlaneLift
variable {O E : Plane}

theorem Live.no_two (h : Live s K) (oe : E ∈ neighbours K O)
    (ca : (neighbours K O).card = 4) (cb : (neighbours K E).card = 4) : False := by
  obtain ⟨a,ma,b,mb,P,Q,_,_,drop⟩ := star_cross (h.star O) (h.star E) oe
    (neighbour_symm oe) ca cb (show (0:ℝ)<1 from zero_lt_one)
  have low := h.primary.trans_le (steiner_le travel (around_network h.spans O E a
    (addAt O P) (addAt E Q) (· = b)))
  rw [h.around_cost dist N dist_comm Plane.dist_def oe ma mb P Q] at low
  linarith only [low,drop]

theorem Live.no_tripod (h : Live s K) (oe : E ∈ neighbours K O) (out : E ∉ s)
    (ca : (neighbours K O).card = 4) (cb : (neighbours K E).card = 3) : False := by
  obtain ⟨a,ma,P,Q,_,_,drop⟩ := star_tripod (h.star O) (h.star E) oe
    (neighbour_symm oe) ca cb (show (0:ℝ)<1 from zero_lt_one)
  have ne : E ≠ O := fun eq => h.noLoop O (eq ▸ oe)
  have n := beyond_network h.spans ne out a (addAt O P) (addAt E Q)
  have paid := h.beyond_cost dist N dist_comm Plane.dist_def oe ma P Q
  rcases drop with bad | ⟨same,less⟩
  · have low := h.primary.trans_le (steiner_le travel n)
    rw [paid] at low
    linarith only [low,bad]
  · have low := h.toChosen.dominates travel n (by rw [paid,same,add_zero])
    rw [h.beyond_cost chord Eucl chord_travel.sym (fun x y => rfl) oe ma P Q] at low
    linarith only [low,less]

theorem Pruned.isolated (h : Pruned s K) (ca : (neighbours K O).card = 4) :
    neighbours K O ⊆ s := by
  intro E oe
  by_contra out
  have lo := h.fork E (neighbour_node oe) out
  have hi := h.toLive.degree_max E
  rcases (show (neighbours K E).card = 3 ∨ (neighbours K E).card = 4 by omega) with e|e
  · exact h.toLive.no_tripod oe out ca e
  exact h.toLive.no_two oe ca e

end Oct.Direct

#print axioms Oct.Direct.Pruned.isolated
