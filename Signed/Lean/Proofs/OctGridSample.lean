import OctGridSelect

/-! There are O(n) active grid cells along a block of scale n. Sampling
the nine rods independently suffices even if several windows coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
noncomputable section
namespace Oct.GridProof
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch
variable {i j v w : Grid} {C U : Finset Grid}

variable {n : ℕ}

def sampleSet (e : Plane × Plane) (n : ℕ) :=
  (Finset.range (n+1)).biUnion fun i => window (Plane.segmentMap e.1 e.2 (i/(n:ℝ)))

theorem sample_size (e : Plane × Plane) (n : ℕ) :
    (sampleSet e n).card ≤ (n+1)*16 := by
  simpa only [sampleSet, card_range] using card_biUnion_le_card_mul (Finset.range (n+1))
    (fun i => window (Plane.segmentMap e.1 e.2 (i/(n:ℝ)))) 16 (fun _ _ => window_card _)

theorem segment_sample {e : Plane × Plane} (hn : 0<n) (bound : dist e.1 e.2 ≤ n)
    (hit : x ∈ Plane.chords.join e.1 e.2) (atX : x ∈ cell i) : i ∈ sampleSet e n := by
  obtain ⟨f,⟨lo,hi⟩,rfl⟩ := hit
  let j := ⌊f*n⌋₊
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have down : (j:ℝ) ≤ f*n := Nat.floor_le (mul_nonneg lo pn.le)
  have up : f*n < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have nj : j ≤ n := by exact_mod_cast (down.trans (mul_le_of_le_one_left pn.le hi))
  apply mem_biUnion.mpr
  refine ⟨j,mem_range.mpr (by omega),window_hit atX ?_⟩
  rw [Plane.segment_length,Real.dist_eq,abs_of_nonneg (by
    exact sub_nonneg.mpr ((div_le_iff₀ pn).mpr down))]
  apply (mul_le_mul_of_nonneg_right bound (by exact sub_nonneg.mpr ((div_le_iff₀ pn).mpr down))).trans
  rw [mul_sub,mul_div_cancel₀ _ pn.ne']
  linarith

theorem rods_card (a : Block) : a.rods.length = 9 := by
  rw [Block.rods,push,List.length_map,← Model.check_arms];rfl

theorem rod_bound (a : Block) (e : Plane × Plane) (he : e ∈ a.rods) :
    dist e.1 e.2 ≤ a.scale := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  change dist (a.place f.1) (a.place f.2) ≤ _
  rw [a.lengths]
  apply mul_le_of_le_one_right a.pos.le
  have len : dist f.1 f.2 ∈ Six.rods.map (fun u => dist u.1 u.2) :=
    List.mem_map.mpr ⟨f,hf,rfl⟩
  rw [Model.check_lengths] at len
  simp only [List.mem_cons,List.not_mem_nil,or_false] at len
  rcases len with c|c|c|c|c|c|c|c|c <;> linarith [r_hi]

theorem list_boxes (E : List (Plane × Plane)) (hn : 0<n)
    (size : ∀ e ∈ E, dist e.1 e.2 ≤ n) :
    ∃ L : Finset Grid, L.card ≤ E.length*((n+1)*16) ∧
      ∀ i, Active (Plane.chords.trace E) i → i ∈ L := by
  classical
  let f := fun e => sampleSet e n
  refine ⟨E.toFinset.biUnion f,?_,?_⟩
  · have h := card_biUnion_le_card_mul E.toFinset f ((n+1)*16) (fun _ _ => sample_size _ _)
    exact h.trans (Nat.mul_le_mul_right _ E.toFinset_card_le)
  rintro i ⟨x,⟨e,he,hit⟩,cellX⟩
  have hit' := segment_sample (e := e) (i := i) (x := x) hn (size e he) hit cellX
  exact mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr he,hit'⟩

theorem part_boxes (a : Block) (hn : 0<n) (size : a.scale ≤ n) :
    ∃ L : Finset Grid, L.card ≤ 144*(n+1) ∧ ∀ i, Active (part a) i → i ∈ L := by
  obtain ⟨L,h,c⟩ := list_boxes a.rods hn (fun e he => (rod_bound a e he).trans size)
  rw [rods_card] at h
  refine ⟨L,by omega,?_⟩
  simpa only [part] using c

end Oct.GridProof
#print axioms Oct.GridProof.part_boxes
