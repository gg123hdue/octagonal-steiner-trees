import OctDirectConnectedCut

/-! Equality classification for arbitrary connected minimizing sets. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Motion.PlaneLift Finset MeasureTheory
open scoped Classical ENNReal
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K : Net} {C : Set Plane} {x y z : Plane}

namespace CutImage

private theorem endpoint (h : Bridge.Rooted.Least dist s ((y,z)::K))
    (pos : ∀ ⦃e⦄, e ∈ (y,z)::K → 0 < dist e.1 e.2)
    (conn : IsPreconnected C) (inc : ↑s ⊆ C) (cov : C ⊆ Plane.chords.trace ((y,z)::K))
    (m : x ∈ Plane.chords.join y z) (eq : chord y z = dist y z) : x ∈ C := by
  have p : 0 < dist y z := pos (e:=(y,z)) List.mem_cons_self
  by_cases left : y = x
  · subst x
    exact head_required h pos conn inc cov
  by_cases right : x = z
  · subst x
    have rev : Bridge.Rooted.Least dist s ((z,y)::K) := by
      refine ⟨h.travel,?_,by simpa only [weight_cons,dist_comm z y] using h.minimum⟩
      intro i hi j hj P hp
      apply h.covers i hi j hj P
      intro e he
      rcases List.mem_cons.mp he with rfl|a
      · exact (hp (z,y) List.mem_cons_self).symm
      exact hp e (List.mem_cons_of_mem _ a)
    refine head_required rev ?_ conn inc ?_
    · intro e he
      rcases List.mem_cons.mp he with rfl|a
      · exact dist_pos.mpr (dist_pos.mp p).symm
      exact pos (List.mem_cons_of_mem _ a)
    intro i hi
    obtain ⟨e,he,hj⟩ := cov hi
    rcases List.mem_cons.mp he with rfl|a
    · exact ⟨(z,y),List.mem_cons_self,((wire_rev y z) ▸
        (show i ∈ wire y z from ⟨dist_pos.mp p,hj⟩) : i ∈ wire z y).2⟩
    exact ⟨_,List.mem_cons_of_mem _ a,hj⟩
  have tri := along m
  have subdiv := h.subdivide tri.le
  have pm : ((y,x)::(x,z)::K).Perm ((x,z)::(y,x)::K) := List.Perm.swap _ _ _
  refine head_required (subdiv.perm pm) ?pos conn inc ?cover
  case cover =>
    intro i hi
    obtain ⟨e,he,hj⟩ := cov hi
    rcases List.mem_cons.mp he with rfl|a
    · have at_edge : i ∈ wire y z := ⟨dist_pos.mp p,hj⟩
      rw [← wire_cut left right tri.symm eq] at at_edge
      rcases at_edge with l|r
      · exact ⟨(y,x),by simp,l.2⟩
      exact ⟨(x,z),List.mem_cons_self,r.2⟩
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a),hj⟩
  intro e he
  rcases List.mem_cons.mp he with rfl|sub
  · exact dist_pos.mpr right
  rcases List.mem_cons.mp sub with rfl|a
  · exact dist_pos.mpr left
  exact pos (List.mem_cons_of_mem _ a)

theorem trace_forced (h : Bridge.Rooted.Least dist s K)
    (positive : ∀ ⦃e⦄, e ∈ K → 0 < dist e.1 e.2)
    (axes : weight chord K = weight dist K)
    (conn : IsPreconnected C) (inc : ↑s ⊆ C) (cov : C ⊆ Plane.chords.trace K) :
    C = Plane.chords.trace K := by
  apply Set.Subset.antisymm cov
  rintro x ⟨⟨a,b⟩,m,l⟩
  have pm := List.perm_cons_erase m
  have same : Plane.chords.trace K = Plane.chords.trace ((a,b)::K.erase (a,b)) := by
    ext z
    change (∃ e ∈ K, z ∈ Plane.chords.join e.1 e.2) ↔
      (∃ e ∈ (a,b)::K.erase (a,b), z ∈ Plane.chords.join e.1 e.2)
    simp only [pm.mem_iff]
  rw [same] at cov
  exact endpoint (h.perm pm) (fun _ i => positive (pm.mem_iff.mpr i)) conn inc cov l
    (chord_of_weight_eq axes m)

end CutImage

def ConnectedOpt (s : Finset Plane) (C : Set Plane) : Prop :=
  IsConnected C ∧ ↑s ⊆ C ∧ μH[1] C = ENNReal.ofReal (steiner dist s)

theorem StandardImage.required (img : StandardImage s C) {D : Set Plane}
    (conn : IsPreconnected D) (inc : ↑s ⊆ D) (cov : D ⊆ C) : D = C := by
  obtain ⟨A,P,lay,rfl⟩ := img
  have cheap : Bridge.Rooted.Least dist s (P.flatMap Block.rods) :=
    ⟨travel,lay.network,lay.realize.le⟩
  apply CutImage.trace_forced cheap _ (layout_chord lay) conn inc cov
  intro e he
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

theorem connected_standard (rule : FullRule) (many : 2 ≤ s.card) (attain : Exact s)
    (conn : IsConnected C) (sub : ↑s ⊆ C)
    (opt : μH[1] C = ENNReal.ofReal (steiner dist s)) : StandardImage s C := by
  obtain ⟨D,img,cover⟩ := connected_capture rule many attain conn sub opt
  rw [img.required conn.isPreconnected sub cover]
  exact img

theorem connected_iff (rule : FullRule) (many : 2 ≤ s.card) (attain : Exact s) :
    ConnectedOpt s C ↔ StandardImage s C := by
  refine ⟨?_,fun h => h.optimal.2⟩
  rintro ⟨a,b,d⟩
  exact connected_standard rule many attain a b d

theorem connected_compact (rule : FullRule) (many : 2 ≤ s.card) (attain : Exact s)
    (h : ConnectedOpt s C) : IsCompact C := ((connected_iff rule many attain).mp h).optimal.1

theorem finite_connected (rule : FullRule) (many : 2 ≤ s.card) (attain : Exact s) :
    Set.Finite {C : Set Plane | ConnectedOpt s C} :=
  (finite_images s).subset (fun _ m => (connected_iff rule many attain).mp m)

end Oct.Direct

#print axioms Oct.Direct.CutImage.trace_forced
#print axioms Oct.Direct.StandardImage.required
#print axioms Oct.Direct.connected_standard
#print axioms Oct.Direct.connected_iff
#print axioms Oct.Direct.connected_compact
#print axioms Oct.Direct.finite_connected
