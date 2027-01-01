import OctBlockNamesOrder
import OctDirectRods

/-! Central inversion preserves all nine unoriented arms, with multiplicities. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Oct.Lattice.Assembly.Block
open Oct.Marked Finset Motion.PlaneLift Oct.Model
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {a d : Block}

local macro "central" : tactic => `(tactic|
  (rw [opposite_place];apply congrArg;apply Plane.ext
   ext <;> simp [p₀,p₁,p₂,p₃,p₄,p₅,J₀,J₁,J₂,J₃,Model.w,Model.b,Model.c] <;> ring))
theorem opp_p0 (a : Block) : a.opposite.place p₀ = a.place p₅ := by central
theorem opp_p1 (a : Block) : a.opposite.place p₁ = a.place p₄ := by central
theorem opp_p2 (a : Block) : a.opposite.place p₂ = a.place p₃ := by central
theorem opp_p3 (a : Block) : a.opposite.place p₃ = a.place p₂ := by central
theorem opp_p4 (a : Block) : a.opposite.place p₄ = a.place p₁ := by central
theorem opp_p5 (a : Block) : a.opposite.place p₅ = a.place p₀ := by central
theorem opp_J0 (a : Block) : a.opposite.place J₀ = a.place J₃ := by central
theorem opp_J1 (a : Block) : a.opposite.place J₁ = a.place J₂ := by central
theorem opp_J2 (a : Block) : a.opposite.place J₂ = a.place J₁ := by central
theorem opp_J3 (a : Block) : a.opposite.place J₃ = a.place J₀ := by central

theorem opposite_sites (a : Block) : a.opposite.sites = a.sites := by
  ext z
  simp only [sites,← check_terminals,Model.six,image_insert,image_singleton,opp_p0,opp_p1,
    opp_p2,opp_p3,opp_p4,opp_p5,mem_insert,mem_singleton]
  tauto

private theorem swap_segment (x y : Plane) :
    Bridge.segment (x,y) = Bridge.segment (y,x) :=
  (Bridge.segment_iff _ _).mpr (.inr rfl)

theorem opposite_rods (a : Block) :
    (a.opposite.rods.map Bridge.segment).Perm (a.rods.map Bridge.segment) := by
  let L := ([(p₀,J₀),(p₁,J₀),(p₂,J₁),(p₃,J₂),(p₄,J₃),(p₅,J₃)] : Net)
  let R := ([(J₀,J₁),(J₁,J₂),(J₂,J₃)] : Net)
  let bill := fun e : Plane × Plane => Bridge.segment (a.place e.1,a.place e.2)
  have rev := (List.reverse_perm (L.map bill)).append (List.reverse_perm (R.map bill))
  simp only [rods,← check_arms,Model.arms,push,List.map_cons,List.map_nil,
    opp_p0,opp_p1,opp_p2,opp_p3,opp_p4,opp_p5,opp_J0,opp_J1,opp_J2,opp_J3]
  rw [swap_segment (a.place J₃) (a.place J₂),swap_segment (a.place J₂) (a.place J₁),
    swap_segment (a.place J₁) (a.place J₀)]
  exact rev

theorem name_cases (same : a.sites = d.sites) :
    a.place = d.place ∨ a.place = d.opposite.place := by
  rcases match_tips same with ⟨start,last⟩|⟨start,last⟩
  · exact .inl (agree (same_scale same) start (next_tip same start last) last)
  have cov := same.trans d.opposite_sites.symm
  rw [← d.opposite_base] at start
  rw [← d.opposite_last] at last
  exact .inr (agree (same_scale cov) start (next_tip cov start last) last)

theorem rods_eq_of_sites (a d : Block) (same : a.sites = d.sites) :
    (a.rods.map Bridge.segment).Perm (d.rods.map Bridge.segment) := by
  rcases name_cases same with eq|eq
  · rw [rods,eq];exact List.Perm.refl _
  rw [rods,eq];exact d.opposite_rods

private theorem rev_join (x y : Plane) : Plane.chords.join x y = Plane.chords.join y x := by
  by_cases e : x = y
  · rw [e]
  ext z
  have eq := congrArg (fun i : Set Plane => z ∈ i) (Oct.Direct.wire_rev x y)
  simpa [Oct.Direct.wire,e,Ne.symm e] using eq

theorem trace_eq_of_sites (a d : Block) (same : a.sites = d.sites) :
    Plane.chords.trace a.rods = Plane.chords.trace d.rods := by
  have inc (b c : Block) (hi : b.sites = c.sites) : Plane.chords.trace b.rods ⊆ Plane.chords.trace c.rods := by
    rintro z ⟨e,m,u⟩
    have k := (rods_eq_of_sites b c hi).mem_iff.mp (List.mem_map.mpr ⟨e,m,rfl⟩ :
      Bridge.segment e ∈ b.rods.map Bridge.segment)
    obtain ⟨f,n,w⟩ := List.mem_map.mp k
    refine ⟨_,n,?_⟩
    rcases (Bridge.segment_iff _ _).mp w with rfl|rfl
    · exact u
    exact (rev_join e.1 e.2) ▸ u
  exact Set.Subset.antisymm (inc a d same) (inc d a same.symm)

end Oct.Lattice.Assembly.Block

#print axioms Oct.Lattice.Assembly.Block.rods_eq_of_sites
#print axioms Oct.Lattice.Assembly.Block.trace_eq_of_sites
