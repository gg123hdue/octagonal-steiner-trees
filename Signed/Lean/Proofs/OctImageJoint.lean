import OctAllImages

/-! At any join, the images of the two subassemblies meet only at
the marked joint. A second common vertex would contradict edge counts.
An interior crossing would contradict minimality at a split rod. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace Oct.Images
open Oct.Motion.PlaneLift Oct.Marked Oct.Lattice Oct.Lattice.Assembly Oct.Direct Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s t l r : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
    {a b : Block} {v x y : Plane} {K L : Net} {C U W : Set Plane}

abbrev rods (P : List Block) := P.flatMap Block.rods
def ink (P : List Block) := Plane.chords.trace (rods P)
def part (b : Block) := Plane.chords.trace b.rods

theorem ink_one (b : Block) : ink [b] = part b := by simp [ink,rods,part]

theorem ink_append (P Q : List Block) : ink (P ++ Q) = ink P ∪ ink Q := by
  ext x
  simp only [ink,rods,List.flatMap_append,Set.mem_union]
  change (∃ e ∈ rods P ++ rods Q, x ∈ Plane.chords.join e.1 e.2) ↔
    (∃ e ∈ rods P, x ∈ Plane.chords.join e.1 e.2) ∨ ∃ e ∈ rods Q, x ∈ Plane.chords.join e.1 e.2
  simp only [List.mem_append,or_and_right,exists_or]

theorem positive {e : Plane × Plane} (he : e ∈ rods P) : 0 < dist e.1 e.2 := by
  obtain ⟨b,_,edge⟩ := List.mem_flatMap.mp he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp edge
  change 0 < dist (b.place f.1) (b.place f.2)
  rw [b.lengths]
  apply mul_pos b.pos
  have len : dist f.1 f.2 ∈ Six.rods.map (fun u => dist u.1 u.2) :=
    List.mem_map.mpr ⟨f,hf,rfl⟩
  rw [Model.check_lengths] at len
  simp only [List.mem_cons,List.not_mem_nil,or_false] at len
  rcases len with c|c|c|c|c|c|c|c|c <;> linarith [r_lo]

theorem two (h : Layout s A P) : 2 ≤ s.card := by
  obtain ⟨_,_⟩ := h.size
  omega

theorem live (h : Layout s A P) : Live s (rods P) :=
  ⟨(standard_primary Unfold.full_rule (two h) h.equality h.network h.realize).1,
    fun _ m => dist_pos.mp (positive m)⟩

theorem compact (h : Layout s A P) : CompactOpt s (ink P) :=
  StandardImage.optimal ⟨_,_,h,rfl⟩

theorem glue (h : Layout s A (P ++ Q)) (g : Layout l B P)
    {D : Assembly.Matrix} (k : Layout r D Q) (i : v ∈ l) (j : v ∈ r) :
    ink P ∩ ink Q = {v} := by
  have all : Live s (rods P ++ rods Q) := by simpa only [rods,List.flatMap_append] using live h
  have cover : nodes (rods P ++ rods Q) = nodes (rods P) ∪ nodes (rods Q) := by
    ext z
    simp only [mem_nodes,List.mem_append,mem_union,or_and_right,exists_or]
  have meet : nodes (rods P) ∩ nodes (rods Q) = {v} := by
    have n := all.size (two h)
    rw [List.length_append,cover] at n
    have a := (live g).size (two g)
    have b := (live k).size (two k)
    have t := card_union_add_card_inter (nodes (rods P)) (nodes (rods Q))
    obtain ⟨z,m⟩ := card_eq_one.mp (show (nodes (rods P) ∩ nodes (rods Q)).card = 1 by omega)
    have vm := mem_inter.mpr (show v ∈ nodes (rods P) ∧ v ∈ nodes (rods Q) from
      ⟨(live g).marks (two g) i,(live k).marks (two k) j⟩)
    rw [m,mem_singleton] at vm
    rw [m,vm]
  ext x
  constructor
  · rintro ⟨⟨e,he,m⟩,⟨f,hf,n⟩⟩
    have ne : e ≠ f := by
      intro same
      subst f
      exact (List.nodup_append.mp all.nodup).2.2 e he e hf rfl
    obtain ⟨a,b⟩ := CutImage.contact all.least (List.mem_append_left _ he)
      (List.mem_append_right _ hf) ne (positive he) (positive hf) m n
    have k : x ∈ nodes (rods P) ∩ nodes (rods Q) :=
      mem_inter.mpr ⟨mem_nodes.mpr ⟨e,he,a⟩,mem_nodes.mpr ⟨f,hf,b⟩⟩
    rw [meet] at k
    exact Set.mem_singleton_iff.mpr (mem_singleton.mp k)
  · rintro rfl
    exact ⟨(compact g).2.2.1 i,(compact k).2.2.1 j⟩

end Oct.Images

#print axioms Oct.Images.glue
