import OctDirectCompactFamily

/-! A compact length minimizer on an exact terminal set coincides with a
standard drawing. This identification uses no discretization of the continuum. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Motion.PlaneLift Finset MeasureTheory
open scoped Classical ENNReal
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {C : Set Plane} {P : List Block}

def CompactOpt (s : Finset Plane) (C : Set Plane) : Prop :=
  IsCompact C ∧ IsConnected C ∧ ↑s ⊆ C ∧ μH[1] C = ENNReal.ofReal (steiner dist s)

private theorem positive {e : Plane × Plane} (he : e ∈ P.flatMap Block.rods) : 0 < dist e.1 e.2 := by
  obtain ⟨a,_,edge⟩ := List.mem_flatMap.mp he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp edge
  change 0 < dist (a.place f.1) (a.place f.2)
  rw [a.lengths]
  apply mul_pos a.pos
  have len : dist f.1 f.2 ∈ Six.rods.map (fun u => dist u.1 u.2) :=
    List.mem_map.mpr ⟨f,hf,rfl⟩
  rw [Model.check_lengths] at len
  simp only [List.mem_cons,List.not_mem_nil,or_false] at len
  rcases len with c|c|c|c|c|c|c|c|c <;> linarith [r_lo]

theorem StandardImage.optimal (img : StandardImage s C) : CompactOpt s C := by
  obtain ⟨A,P,lay,rfl⟩ := img
  have two : 2 ≤ s.card := by obtain ⟨p,k⟩ := lay.size;omega
  let K := P.flatMap Block.rods
  have cheap : Bridge.Rooted.Least dist s K := ⟨travel,lay.network,lay.realize.le⟩
  have support (x : Plane) (hx : x ∈ nodes K) : ∃ t ∈ s, Linked K x t := by
    obtain ⟨e,he,m⟩ := mem_nodes.mp hx
    obtain ⟨t,ht,p⟩ := cheap.support he (positive he)
    refine ⟨t,ht,?_⟩
    rcases m with rfl|rfl
    · exact p
    exact (linked_edge he).symm.trans p
  have net : Network (nodes K) K := by
    intro x hx y hy
    obtain ⟨i,mi,l⟩ := support x hx
    obtain ⟨j,mj,r⟩ := support y hy
    exact l.trans ((lay.network _ mi _ mj).trans r.symm)
  have inc : (↑s : Set Plane) ⊆ Plane.chords.trace K := by
    intro x hx
    obtain ⟨e,he,rfl|rfl⟩ := lay.network.in_nodes two hx
    · exact ⟨_,he,Plane.chords.left _ _⟩
    exact ⟨_,he,Plane.chords.right _ _⟩
  have conn : IsConnected (Plane.chords.trace K) := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
    exact ⟨⟨x,inc hx⟩,Plane.chords.trace_preconnected net⟩
  refine ⟨Plane.chords.trace_compact K,conn,inc,le_antisymm ?_ (Haus.lower conn inc)⟩
  simpa only [lay.realize] using Plane.chords.trace_bill (P.flatMap Block.rods)

theorem compact_standard (rule : FullRule) (many : 2 ≤ s.card) (attain : Exact s)
    (cp : IsCompact C) (conn : IsConnected C) (sub : ↑s ⊆ C)
    (opt : μH[1] C = ENNReal.ofReal (steiner dist s)) : StandardImage s C := by
  apply mem_candidates.mp
  apply Capture.optimal_capture _ many cp conn sub opt
  intro T hs eq L good
  have net : Network s L := fun _ m _ n => good.network _ (hs m) _ (hs n)
  exact mem_candidates.mpr (primary_trace rule many attain net (good.cost.trans eq) (fun _ m => good.distinct m))

theorem compact_iff (rule : FullRule) (many : 2 ≤ s.card) (attain : Exact s) :
    CompactOpt s C ↔ StandardImage s C := by
  refine ⟨?_,StandardImage.optimal⟩
  rintro ⟨a,b,d,e⟩
  exact compact_standard rule many attain a b d e

theorem finite_compact (rule : FullRule) (many : 2 ≤ s.card) (attain : Exact s) :
    Set.Finite {C : Set Plane | CompactOpt s C} := by
  apply (finite_images s).subset
  exact fun _ m => (compact_iff rule many attain).mp m

theorem candidates_iff (rule : FullRule) (many : 2 ≤ s.card) (attain : Exact s) :
    C ∈ candidates s ↔ CompactOpt s C :=
  mem_candidates.trans (compact_iff rule many attain).symm

end Oct.Direct

#print axioms Oct.Direct.StandardImage.optimal
#print axioms Oct.Direct.compact_standard
#print axioms Oct.Direct.compact_iff
#print axioms Oct.Direct.finite_compact
#print axioms Oct.Direct.candidates_iff
