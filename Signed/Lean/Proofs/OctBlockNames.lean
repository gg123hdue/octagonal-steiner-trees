import OctBlockNamesSlots

/-! Candidate images are chosen by selecting the requisite number of
distinct six-site names from the canonical finite catalogue. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Finset
open scoped Classical
variable {s : Finset Plane} {P Q : List Block} {A : Assembly.Matrix} {C : Set Plane}

/-- Forget the order of blocks, preserving the six sites that identify each one. -/
def siteFamily (P : List Block) : Finset (Finset Plane) := (P.map Block.sites).toFinset

theorem mem_siteFamily {u : Finset Plane} :
    u ∈ siteFamily P ↔ ∃ b ∈ P, b.sites = u := by simp [siteFamily]

theorem layout_names (lay : Layout s A P) : (P.map Block.sites).Nodup := by
  apply List.pairwise_map.mpr
  exact lay.few.imp (by
    intro a b small same
    rw [same,inter_self,b.card] at small
    omega)

theorem names_size (lay : Layout s A P) :
    (siteFamily P).card = (s.card-1)/5 := by
  rw [siteFamily,List.toFinset_card_of_nodup (layout_names lay),List.length_map,lay.size.2]
  omega

theorem names_subset (lay : Layout s A P) : siteFamily P ⊆ blockPool s := by
  intro u m
  obtain ⟨b,hb,rfl⟩ := mem_siteFamily.mp m
  exact (eligible_layout lay hb).in_pool

def oneImage (u : Finset Plane) : Set Plane :=
  if h : ∃ a : Block, a.sites = u then Plane.chords.trace h.choose.rods else ∅

theorem oneImage_sites (a : Block) : oneImage a.sites = Plane.chords.trace a.rods := by
  have h : ∃ b : Block, b.sites = a.sites := ⟨a,rfl⟩
  rw [oneImage,dite_eq_left h]
  exact Block.trace_eq_of_sites _ _ h.choose_spec

def familyImage (G : Finset (Finset Plane)) : Set Plane := ⋃ u ∈ G, oneImage u

theorem family_image (P : List Block) :
    familyImage (siteFamily P) = Plane.chords.trace (P.flatMap Block.rods) := by
  ext z
  rw [familyImage]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨u,m,k⟩
    obtain ⟨b,hb,rfl⟩ := mem_siteFamily.mp m
    rw [oneImage_sites] at k
    obtain ⟨e,he,h⟩ := k
    exact ⟨_,List.mem_flatMap.mpr ⟨_,hb,he⟩,h⟩
  rintro ⟨e,he,q⟩
  obtain ⟨b,hb,k⟩ := List.mem_flatMap.mp he
  exact ⟨_,mem_siteFamily.mpr ⟨b,hb,rfl⟩,by rw [oneImage_sites];exact ⟨_,k,q⟩⟩

theorem trace_same_sites (eq : siteFamily P = siteFamily Q) :
    Plane.chords.trace (P.flatMap Block.rods) = Plane.chords.trace (Q.flatMap Block.rods) := by
  rw [← family_image,← family_image,eq]

theorem candidates_card (s : Finset Plane) :
    (candidates s).card ≤ Nat.choose (8*s.card) ((s.card-1)/5) := by
  let all := (blockPool s).powersetCard ((s.card-1)/5)
  have sub : candidates s ⊆ all.image familyImage := by
    intro C h
    obtain ⟨_,P,lay,rfl⟩ := mem_candidates.mp h
    exact mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨names_subset lay,names_size lay⟩,family_image P⟩
  have ub : all.card ≤ Nat.choose (8*s.card) ((s.card-1)/5) := by
    unfold all
    rw [card_powersetCard]
    exact Nat.choose_le_choose _ (blockPool_card s)
  exact (card_le_card sub).trans (card_image_le.trans ub)

theorem standard_image_bound (s : Finset Plane) :
    Set.ncard {C : Set Plane | StandardImage s C} ≤ Nat.choose (8*s.card) ((s.card-1)/5) := by
  have eq : {C : Set Plane | StandardImage s C} = (↑(candidates s) : Set (Set Plane)) :=
    Set.ext fun _ => mem_candidates.symm
  rw [eq,Set.ncard_coe_finset]
  exact candidates_card s

end Oct.Direct

#print axioms Oct.Direct.layout_names
#print axioms Oct.Direct.trace_same_sites
#print axioms Oct.Direct.candidates_card
#print axioms Oct.Direct.standard_image_bound
