import OctImageSide
import OctBlockNames

/-! The marked decomposition is determined by the image, regardless of
the order of construction, the naming maps, or redundant subdivisions. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace Oct.Images
open Oct.Marked Oct.Lattice Oct.Lattice.Assembly Oct.Direct Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s t l r : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
    {a b : Block} {v x y : Plane} {K L : Net} {C U W : Set Plane}

theorem recover (p : Layout s A P) (q : Layout s B Q)
    (h : ink P ⊆ ink Q) : siteFamily P ⊆ siteFamily Q := by
  intro u m
  obtain ⟨b,hb,rfl⟩ := mem_siteFamily.mp m
  obtain ⟨a,ha,sub⟩ := locate q ((part_in hb).trans h)
    (fun _ v hit => marks p hb v hit)
  have inc : b.sites ⊆ a.sites :=
    fun _ hx => marks q ha (sites_in_layout p hb hx) (sub (sites_part b hx))
  exact mem_siteFamily.mpr ⟨a,ha,(eq_of_subset_of_card_le inc (by rw [a.card,b.card])).symm⟩

theorem same_sites (p : Layout s A P) (q : Layout s B Q)
    (h : ink P = ink Q) : siteFamily P = siteFamily Q :=
  Subset.antisymm (recover p q h.subset) (recover q p h.symm.subset)

theorem same_iff (p : Layout s A P) (q : Layout s B Q) :
    ink P = ink Q ↔ siteFamily P = siteFamily Q :=
  ⟨same_sites p q,trace_same_sites⟩

def Families (s : Finset Plane) : Set (Finset (Finset Plane)) :=
  {u | ∃ A P, Layout s A P ∧ siteFamily P = u}

theorem names_bij (s : Finset Plane) :
    Set.BijOn familyImage (Families s) {C : Set Plane | StandardImage s C} := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨A,P,lay,rfl⟩
    exact ⟨A,P,lay,family_image P⟩
  · rintro _ ⟨A,P,p,rfl⟩ _ ⟨B,Q,q,rfl⟩ eq
    rw [family_image,family_image] at eq
    exact same_sites p q eq
  · rintro C ⟨A,P,p,rfl⟩
    exact ⟨_,⟨A,P,p,rfl⟩,family_image P⟩

theorem image_set (two : 2 ≤ s.card) (eq : Exact s) :
    {C : Set Plane | ConnectedOpt s C} = {C : Set Plane | StandardImage s C} :=
  Set.ext fun _ => every_connected two eq

theorem bijection (two : 2 ≤ s.card) (eq : Exact s) :
    Set.BijOn familyImage (Families s) {C : Set Plane | ConnectedOpt s C} := by
  rw [image_set two eq]
  exact names_bij s

theorem count (two : 2 ≤ s.card) (eq : Exact s) :
    Set.ncard {C : Set Plane | ConnectedOpt s C} = (Families s).ncard :=
  (bijection two eq).ncard_eq.symm

theorem upper (two : 2 ≤ s.card) (eq : Exact s) :
    Set.ncard {C : Set Plane | ConnectedOpt s C} ≤ Nat.choose (8*s.card) ((s.card-1)/5) := by
  rw [image_set two eq]
  exact standard_image_bound s

end Oct.Images

#print axioms Oct.Images.same_sites
#print axioms Oct.Images.same_iff
#print axioms Oct.Images.bijection
#print axioms Oct.Images.count
#print axioms Oct.Images.upper
