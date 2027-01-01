import OctDirectStandardCover
import OctContinuumCapture

/-! A finite universe of actual rod subsets, determined by two marked tips
and an octagon symmetry for each feasible block. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Motion.PlaneLift Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K L : Net} {A : Assembly.Matrix} {P : List Block}

def StandardImage (s : Finset Plane) (C : Set Plane) : Prop :=
  ∃ A P, Layout s A P ∧ C = Plane.chords.trace (P.flatMap Block.rods)

private abbrev Code := Plane × Plane × ℕ × Bool

private def decode (c : Code) (p : Plane) : Plane :=
  ⟨c.1.pt + dist c.1 c.2.1 • spin c.2.2.1 (reflect c.2.2.2 p.pt)⟩

private def codes (s : Finset Plane) : Finset Code :=
  s ×ˢ s ×ˢ range 8 ×ˢ univ

private theorem encoded (b : Block) (ok : b.sites ⊆ s) :
    ∃ c ∈ codes s, decode c = b.place := by
  obtain ⟨k,e,bnd,rot⟩ := b.symmetry.frame
  have first : b.place Model.p₀ ∈ s := ok (mem_image.mpr
    ⟨_,by rw [← Model.check_terminals];simp [Model.six],rfl⟩)
  have second : b.place Model.p₁ ∈ s := ok (mem_image.mpr
    ⟨_,by rw [← Model.check_terminals];simp [Model.six],rfl⟩)
  have zero : b.orient 0 = 0 := by simpa using b.symmetry.sub 0 0
  have base : (b.place Model.p₀).pt = b.base := by simp [Block.place,Model.p₀,zero]
  refine ⟨(b.place Model.p₀,b.place Model.p₁,k,e),by simp [codes,first,second,bnd],?_⟩
  funext p
  apply Plane.ext
  change (b.place Model.p₀).pt + dist (b.place Model.p₀) (b.place Model.p₁) •
    spin k (reflect e p.pt) = b.base + b.scale • b.orient p.pt
  rw [base,b.lengths,Model.d01,mul_one,rot]

def possibleRods (s : Finset Plane) : Finset (Plane × Plane) :=
  ((codes s).toList.flatMap (fun c => push (decode c) Six.rods)).toFinset

theorem sites_in_layout (lay : Layout s A P) {b : Block} (m : b ∈ P) : b.sites ⊆ s := by
  induction lay with
  | one c => obtain rfl := List.mem_singleton.mp m;exact Subset.refl _
  | join d _ _ _ l r =>
    rcases List.mem_append.mp m with a|a
    · exact (l a).trans d.lc
    exact (r a).trans d.rc

theorem in_possible (lay : Layout s A P) {e : Plane × Plane}
    (h : e ∈ P.flatMap Block.rods) : e ∈ possibleRods s := by
  obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp h
  obtain ⟨c,hc,eq⟩ := encoded b (sites_in_layout lay hb)
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c,mem_toList.mpr hc,by rw [eq];exact he⟩)

/-- Multiple edge occurrences have the same image. -/
theorem trace_finset (K : Net) : Plane.chords.trace K.toFinset.toList = Plane.chords.trace K := by
  ext z
  change (∃ e ∈ K.toFinset.toList, z ∈ Plane.chords.join e.1 e.2) ↔
    ∃ e ∈ K, z ∈ Plane.chords.join e.1 e.2
  simp

theorem finite_images (s : Finset Plane) : Set.Finite {C : Set Plane | StandardImage s C} := by
  let all := (possibleRods s).powerset.image (fun E => Plane.chords.trace E.toList)
  apply (all.finite_toSet).subset
  rintro C ⟨A,P,lay,rfl⟩
  exact mem_image.mpr ⟨(P.flatMap Block.rods).toFinset,mem_powerset.mpr
    (fun _ m => in_possible lay (List.mem_toFinset.mp m)),trace_finset _⟩

def candidates (s : Finset Plane) : Finset (Set Plane) := (finite_images s).toFinset

theorem mem_candidates {C : Set Plane} : C ∈ candidates s ↔ StandardImage s C :=
  (finite_images s).mem_toFinset

end Oct.Direct

#print axioms Oct.Direct.finite_images
