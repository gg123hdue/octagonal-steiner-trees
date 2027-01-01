import OctSignedCase

/-! Fixed coloured trees on weak octagonal disks. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Finset Oct.Lattice.Assembly
open scoped Classical

variable {V W : Type} [DecidableEq V] [DecidableEq W]
    {D : Complex V} {B : Complex W} {p : V → Vec} {q : W → Vec}
    {S : Finset (Label D)}

theorem split_image {I J : Type} [DecidableEq I] [DecidableEq J]
    {s l r : Finset I} {i : I} {f : I → J} (inj : Function.Injective f)
    (k : Split s i l r) : Split (s.image f) (f i) (l.image f) (r.image f) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [←image_union,k.join,image_insert]
  · rw [←image_inter _ _ inj,k.joint,image_singleton]
  · rw [card_image_of_injective _ inj]; exact k.two_left
  · rw [card_image_of_injective _ inj]; exact k.two_right

theorem clear_renamed (g : Polygon D) (e : IsoDisk D B (dev p) (dev q))
    (h : Clear D S p) : Clear B (S.image e.label) q := by
  intro i l r k
  have first := split_image e.rev.lab_inj k
  rw [image_image,show e.rev.label ∘ e.label = id from funext e.lab_inv,image_id] at first
  have second := h first
  unfold cost at *
  rw [e.steiner_eq g]
  rwa [e.rev.steiner_eq (e.polygon g),e.rev.steiner_eq (e.polygon g)] at second

theorem renamed_marks (g : Polygon D) (e : IsoDisk D B (dev p) (dev q))
    (pos : Positive D (dev p)) (h : Clear D S p)
    (high : cost D S p ≤ Oct.alpha * plain D S p) :
    Positive B (dev q) ∧ Clear B (S.image e.label) q ∧
    cost B (S.image e.label) q ≤ Oct.alpha * plain B (S.image e.label) q ∧
    (S.image e.label).image (fun i => dev q i.val) = S.image (fun i => dev p i.val) := by
  refine ⟨e.positive g pos,clear_renamed g e h,?_,?_⟩
  · have px : plain B (S.image e.label) q = plain D S p := e.price_eq g id S
    rw [px,cost,e.steiner_eq g]
    exact high
  · rw [image_image]
    exact image_congr fun i _ => e.place i.val i.property

/-- A bijection with all the actual labels keeps the distinguished
terminal names even when several coordinates have the same value. -/
theorem disk_home {I : Type} [DecidableEq I] (S : Finset I) {o : I} (ho : o ∈ S) :
    ∃ (M : Type) (_ft : Fintype M) (_dc : DecidableEq M) (a : Option M ↪ I),
      Fintype.card M + 1 = S.card ∧ univ.image a = S := by
  let M := {i : ↥S // i ≠ ⟨o,ho⟩}
  let g : Option M ≃ ↥S := Equiv.optionSubtypeNe (⟨o,ho⟩ : ↥S)
  let a : Option M ↪ I :=
    ⟨fun i => (g i).val,fun _ _ e => g.injective (Subtype.ext e)⟩
  refine ⟨M,inferInstance,inferInstance,a,?_,?_⟩
  · exact (show Fintype.card (Option M) = Fintype.card M + 1 from Fintype.card_option).symm.trans ((Fintype.card_congr g).trans (Fintype.card_coe S))
  · ext i
    constructor
    · intro u
      obtain ⟨v,_,rfl⟩ := mem_image.mp u
      exact (g v).property
    · intro h
      obtain ⟨v,e⟩ := g.surjective ⟨i,h⟩
      exact mem_image.mpr ⟨v,mem_univ _,congrArg Subtype.val e⟩
end Oct.FixedType
