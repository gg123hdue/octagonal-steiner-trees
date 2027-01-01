import OctSwitchForce

/-! The forced templates already use every available block. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Oct.Switch
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Motion.PlaneLift Finset Oct.Direct
open scoped Classical

variable {k : ℕ} {P : List Block} {A : Assembly.Matrix}

theorem few_shared (few : P.Pairwise (fun a b => (a.sites ∩ b.sites).card ≤ 1))
    {a b : Block} (m : a ∈ P) (n : b ∈ P) :
    a.sites = b.sites ∨ (a.sites ∩ b.sites).card ≤ 1 := by
  induction P with
  | nil => simp at m
  | cons c P ih =>
    obtain ⟨step,rest⟩ := List.pairwise_cons.mp few
    rcases List.mem_cons.mp m with rfl|ma <;> rcases List.mem_cons.mp n with rfl|mb
    · exact .inl rfl
    · exact .inr (step _ mb)
    · rw [inter_comm];exact .inr (step _ ma)
    exact ih rest ma mb

theorem layout_frame (lay : Layout (terminals k) A P) :
    Frame k (fun S => S.image pt ∈ siteFamily P) := by
  constructor
  · intro i hi
    obtain ⟨a,ma,ha⟩ := (lay.tree.cover (pt i)).mp (mem_image_of_mem _ hi)
    obtain ⟨S,_,e⟩ := grid_shape lay ma
    rw [e] at ha
    obtain ⟨j,hj,eq⟩ := mem_image.mp ha
    exact ⟨S,mem_siteFamily.mpr ⟨a,ma,e⟩,pt_inj eq ▸ hj⟩
  · intro S hs
    obtain ⟨a,ma,e⟩ := mem_siteFamily.mp hs
    obtain ⟨U,shape,eq⟩ := grid_shape lay ma
    have same := lift_inj pt_inj (e.symm.trans eq)
    subst U
    refine ⟨shape,?_⟩
    intro i hi
    have sub := sites_in_layout lay ma
    rw [e] at sub
    obtain ⟨j,hj,eq⟩ := mem_image.mp (sub (mem_image_of_mem _ hi))
    exact fits_board k i (pt_inj eq ▸ hj)
  intro S U hs hu
  obtain ⟨a,ma,e⟩ := mem_siteFamily.mp hs
  obtain ⟨b,mb,d⟩ := mem_siteFamily.mp hu
  have f := few_shared lay.few ma mb
  rwa [e,d,(lift_inj pt_inj).eq_iff,← image_inter _ _ pt_inj,card_image_of_injective _ pt_inj] at f

theorem choices_complete (lay : Layout (terminals k) A P) : siteFamily P ∈ choices k := by
  obtain ⟨l,len,sub⟩ := (layout_frame lay).pattern_subset
  have inc : siteFamily (pattern l) ⊆ siteFamily P := by
    rw [← names_eq]
    intro S hs
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hs
    exact sub _ hu
  obtain ⟨B,h⟩ := (plan_pattern l).packet.1
  rw [len] at h
  have eq := eq_of_subset_of_card_le inc (by rw [names_size lay,names_size h,terminals])
  subst k
  exact mem_image.mpr ⟨l.get,mem_univ _,by rw [List.ofFn_get,eq]⟩

theorem choices_iff {U : Finset (Finset Plane)} :
    U ∈ choices k ↔ ∃ A P, Layout (terminals k) A P ∧ U = siteFamily P := by
  refine ⟨choices_layout,?_⟩
  rintro ⟨A,P,lay,rfl⟩
  exact choices_complete lay

end Oct.Switch
#print axioms Oct.Switch.choices_complete
#print axioms Oct.Switch.choices_iff
