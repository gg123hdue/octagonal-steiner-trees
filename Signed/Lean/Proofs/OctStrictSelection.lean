import OctStrictTri
import OctStrictStar

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Direct.Tie
open Oct.Lattice Oct.Marked Oct.Motion.PlaneLift Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
local notation "Net" => List (Plane × Plane)
variable {s t : Finset Plane} {K L : Net}
variable {G : V → ℝ} {O E : Plane}

theorem Base.no_tripod (h : Base s K) (norm : StrictCost G) (tie : LocalMin s K G)
    (oe : E ∈ neighbours K O) (out : E ∉ s)
    (ca : (neighbours K O).card = 4) (cb : (neighbours K E).card = 3) : False := by
  obtain ⟨ε,ep,key⟩ := tie
  obtain ⟨a,ma,P,Q,hp,hq,drop⟩ := strong_tripod norm (h.star O) (h.star E) oe
    (neighbour_symm oe) ca cb ep
  have ne : E ≠ O := fun eq => h.noLoop O (eq ▸ oe)
  have n := beyond_network h.spans ne out a (addAt O P) (addAt E Q)
  have paid := h.beyond_cost dist N dist_comm Plane.dist_def oe ma P Q
  rcases drop with bad | ⟨same,less⟩
  · have low := h.primary.trans_le (steiner_le travel n)
    rw [paid] at low
    linarith only [low,bad]
  · have low := key _ (beyond_near (neighbour_node (neighbour_symm oe)) a E ep hp hq) n (by rw [paid,same,add_zero])
    rw [h.beyond_cost (cost G) G (symmetric norm) (fun x y => rfl) oe ma P Q] at low
    linarith only [low,less]

theorem Reduced.isolated (h : Reduced s K) (norm : StrictCost G) (tie : LocalMin s K G)
    (ca : (neighbours K O).card = 4) :
    neighbours K O ⊆ s := by
  intro E oe
  by_contra out
  have lo := h.fork E (neighbour_node oe) out
  have hi := h.toBase.degree_max E
  rcases (show (neighbours K E).card = 3 ∨ (neighbours K E).card = 4 by omega) with e|e
  · exact h.toBase.no_tripod norm tie oe out ca e
  exact h.toBase.no_two oe ca e

private theorem entire_cross (h : Base s K) (many : 2 ≤ s.card)
    (leaf : ∀ x ∈ s, (neighbours K x).card = 1)
    {x : Plane} (hx : x ∈ nodes K) (out : x ∉ s) (arms : neighbours K x ⊆ s) :
    neighbours K x = s ∧ nodes K = insert x s := by
  let U := insert x (neighbours K x)
  have closed (i j : Plane) (adj : j ∈ neighbours K i) (hi : i ∈ U) : j ∈ U := by
    rcases mem_insert.mp hi with rfl|arm
    · exact mem_insert_of_mem adj
    have eq := card_le_one.mp (leaf i (arms arm)).le j adj x (neighbour_symm arm)
    exact mem_insert.mpr (.inl eq)
  have all : nodes K ⊆ U := by
    intro z hz
    apply (h.connected x hx z hz (fun v => v ∈ U) ?_).mp (mem_insert_self _ _)
    rintro ⟨i,j⟩ he
    have k : j ∈ neighbours K i := mem_neighbours.mpr (.inl he)
    exact ⟨closed i j k,closed j i (neighbour_symm k)⟩
  have full : neighbours K x = s := by
    apply Finset.Subset.antisymm arms
    intro y hy
    exact (mem_insert.mp (all (h.marks many hy))).resolve_left (fun e => out (e ▸ hy))
  unfold U at all
  rw [full] at all
  exact ⟨full,Finset.Subset.antisymm all (insert_subset hx (h.marks many))⟩

private theorem resolve (many : 3 ≤ s.card) (h : Reduced s K) (norm : StrictCost G) (tie : LocalMin s K G)
    (leaf : ∀ x ∈ s, (neighbours K x).card = 1)
    (degree : ∀ x ∈ nodes K, x ∉ s → (neighbours K x).card ≤ 4)
    (isolated : ∀ x ∈ nodes K, x ∉ s → (neighbours K x).card = 4 → neighbours K x ⊆ s) :
    (∃ x ∈ nodes K, x ∉ s ∧ (neighbours K x).card = 4 ∧ neighbours K x = s ∧
      nodes K = insert x s) ∨ FullPlacement s K := by
  have two : 2 ≤ s.card := by omega
  by_cases cross : ∃ x ∈ nodes K, x ∉ s ∧ (neighbours K x).card = 4
  · obtain ⟨x,hx,out,four⟩ := cross
    exact .inl ⟨x,hx,out,four,entire_cross h.toBase two leaf hx out (isolated x hx out four)⟩
  apply Or.inr
  apply tie_full many h.toBase norm tie
  refine ⟨h.toBase.nonempty two,h.toBase.marks two,h.toBase.size two,h.toBase.connected,leaf,?_⟩
  intro x hx out
  have ge := h.fork x hx out
  have le := degree x hx out
  have ne : (neighbours K x).card ≠ 4 := fun eq => cross ⟨x,hx,out,eq⟩
  omega


/-- Local secondary minimality in an arbitrary strictly convex norm
suffices for the cross or single-frame alternative. -/
theorem local_selection (many : 3 ≤ s.card)
    (h : Reduced s K) (norm : StrictCost G) (tie : LocalMin s K G) (leaves : Full s K) :
    Cross s K ∨ FullPlacement s K := by
  rcases resolve many h norm tie leaves
      (fun x _ _ => h.toBase.degree_max x)
      (fun _ _ _ card => h.isolated norm tie card) with alt|done
  · obtain ⟨x,hx,out,card,sites,nodesEq⟩ := alt
    have k := degree_four (fun _ hi _ hj ne => (h.toBase.star x).compatible hi hj ne) card
    rw [sites] at k
    exact .inl ⟨x,hx,out,card,sites,nodesEq,k⟩
  · exact .inr done

end Oct.Direct.Tie
#print axioms Oct.Direct.Tie.Reduced.isolated
#print axioms Oct.Direct.Tie.local_selection
