import OctImageJoint

/-! Recover the six marked sites of a subassembly directly by
intersecting its image with the entire set of marks. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace Oct.Images
open Oct.Marked Oct.Lattice Oct.Lattice.Assembly Oct.Direct Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s t l r : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
    {a b : Block} {v x y : Plane} {K L : Net} {C U W : Set Plane}

theorem part_in (h : b ∈ P) : part b ⊆ ink P := by
  rintro x ⟨e,he,z⟩
  exact ⟨e,List.mem_flatMap.mpr ⟨b,h,he⟩,z⟩

theorem sites_part (b : Block) : (↑b.sites : Set Plane) ⊆ part b := by
  rw [← ink_one]
  exact (compact (.one b)).2.2.1

theorem left_mark (g : Layout r B Q) (sep : ink P ∩ ink Q = {v})
    (d : Divide s l r v) (xs : x ∈ s) (xp : x ∈ ink P) : x ∈ l := by
  rcases d.either xs with a|a
  · exact a
  have hit : x ∈ ink P ∩ ink Q := ⟨xp,(compact g).2.2.1 a⟩
  rw [sep,Set.mem_singleton_iff] at hit
  exact hit.symm ▸ d.both.1

theorem marks (h : Layout s A P) (hb : b ∈ P) (xs : x ∈ s) (hit : x ∈ part b) :
    x ∈ b.sites := by
  induction h with
  | one c =>
    obtain rfl := List.mem_singleton.mp hb
    exact xs
  | join d a c test i j =>
    have sep := glue (.join d a c test) a c d.both.1 d.both.2
    rcases List.mem_append.mp hb with m|m
    · exact i m (left_mark c sep d xs (part_in m hit))
    exact j m (left_mark a (Set.inter_comm _ _ |>.trans sep) d.flip xs (part_in m hit))

end Oct.Images

#print axioms Oct.Images.marks
