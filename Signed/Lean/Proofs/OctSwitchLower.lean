import OctSwitchBoard

/-! The coordinate family remembers every binary choice. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Oct.Switch
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Motion.PlaneLift Finset Oct.Direct
open scoped Classical

theorem lift_inj {α β : Type} [DecidableEq β] {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Finset.image f) := by
  intro a c same
  ext x
  simpa only [mem_image, hf.eq_iff,exists_eq_right] using (Finset.ext_iff.mp same (f x))

def names : List Bool → Finset (Finset Grid)
  | [] => {rect 0 2,rect 1 0}
  | b::l => {rect 0 2,rect 1 0,bridge b} ∪ (names l).image (image τ)

theorem names_eq (l : List Bool) :
    (names l).image (image pt) = siteFamily (pattern l) := by
  induction l with
  | nil => simp [names,pattern,fixed,siteFamily,I_sites]
  | cons b l ih =>
    have moved : siteFamily ((pattern l).map T.after) = (siteFamily (pattern l)).image (image T.place) := by
      ext S
      simp [mem_siteFamily,Block.shifted]
    have back : ((names l).image (image τ)).image (image pt) =
        siteFamily ((pattern l).map T.after) := by
      rw [moved,← ih,image_image,image_image]
      exact congrArg (fun f => (names l).image f) (funext fun s => (move_sites s).symm)
    have tip : (middle b).sites = (bridge b).image pt := by cases b;exact I_sites ..;exact J_sites ..
    rw [pattern,names,image_union,back]
    simp [siteFamily,fixed,I_sites,tip]

theorem small_point (b : Bool) : ∀ S ∈ ({rect 0 2,rect 1 0,bridge b} : Finset (Finset Grid)),
    ∃ i ∈ S, rank i < 10 := by cases b <;> decide

theorem high_tail (l : List Bool) {S : Finset Grid}
    (m : S ∈ (names l).image (image τ)) : ∀ i ∈ S, 10 ≤ rank i := by
  obtain ⟨U,hU,rfl⟩ := mem_image.mp m
  have u : U.image pt ∈ siteFamily (pattern l) := by rw [← names_eq];exact mem_image_of_mem _ hU
  obtain ⟨b,hb,e⟩ := mem_siteFamily.mp u
  obtain ⟨A,lay⟩ := (plan_pattern l).packet.1
  have sub := sites_in_layout lay hb
  rw [e] at sub
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have m' := (mem_image_of_mem pt hj)
  have k := (board_bounds l.length j (by simpa only [mem_image,pt_inj.eq_iff,exists_eq_right] using sub m')).1
  rw [rank_step];omega

theorem names_inj : Function.Injective names := by
  have apart (b : Bool) (l : List Bool) {S : Finset Grid}
      (m : S ∈ ({rect 0 2,rect 1 0,bridge b} : Finset (Finset Grid))) :
      S ∉ (names l).image (image τ) := by
    obtain ⟨i,hi,u⟩ := small_point b S m
    exact fun k => (high_tail l k i hi).not_gt u
  intro l
  induction l with
  | nil =>
    intro r eq
    cases r with
    | nil => rfl
    | cons d t =>
      have m : bridge d ∈ names [] := by rw [eq,names];exact mem_union_left _ (by simp)
      have no : bridge d ∉ names [] := by cases d <;> decide
      contradiction
  | cons b l ih =>
    intro r eq
    have m : bridge b ∈ names r := by rw [← eq,names];exact mem_union_left _ (by simp)
    cases r with
    | nil =>
      have no : bridge b ∉ names [] := by cases b <;> decide
      contradiction
    | cons d t =>
      rw [names] at m
      have hd := (mem_union.mp m).resolve_right (apart b t (by simp))
      have bd : b = d := by revert hd;cases b <;> cases d <;> decide
      subst d
      rw [names,names] at eq
      have tail : (names l).image (image τ) = (names t).image (image τ) := by
        ext S
        by_cases h : S ∈ ({rect 0 2,rect 1 0,bridge b} : Finset (Finset Grid))
        · simp only [apart b l h,apart b t h]
        simpa only [mem_union,h,false_or] using (Finset.ext_iff.mp eq S)
      exact congrArg (List.cons b) (ih (lift_inj (lift_inj τ_inj) tail))

def choices (k : ℕ) := (univ : Finset (Fin k → Bool)).image (fun f => siteFamily (pattern (List.ofFn f)))

theorem choices_card (k : ℕ) : (choices k).card = 2^k := by
  have inj : Function.Injective (fun f : Fin k → Bool => siteFamily (pattern (List.ofFn f))) := by
    intro a b eq
    dsimp only at eq
    rw [← names_eq,← names_eq] at eq
    apply List.ofFn_injective
    apply names_inj
    exact lift_inj (lift_inj pt_inj) eq
  rw [choices,card_image_of_injective _ inj,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

theorem choices_layout {k : ℕ} {U : Finset (Finset Plane)} (m : U ∈ choices k) :
    ∃ A P, Layout (terminals k) A P ∧ U = siteFamily P := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp m
  obtain ⟨A,lay⟩ := (plan_pattern (List.ofFn f)).packet.1
  rw [List.length_ofFn] at lay
  exact ⟨_,_,lay,rfl⟩

end Oct.Switch

#print axioms Oct.Switch.choices_card
#print axioms Oct.Switch.choices_layout
