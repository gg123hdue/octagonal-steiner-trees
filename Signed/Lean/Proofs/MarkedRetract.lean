import MarkedShortest
import MarkedArcEdge

/-!
Distance from the initial vertex, truncated to the chain length, gives a
nonexpanding retraction. The fixing property is an equality of abstract
representatives, even before any metric quotient.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {D C F : Complex V} {p : V → Plane}
  {q a b z : V} {d : ℝ} {γ : ℝ → Point C}

structure Retracts (D C : Complex V) (p : V → Plane) (r : Point D → Point C) : Prop where
  fixes : ∀ x : Point D, x.val ∈ realization C → (r x).val = x.val
  short : ∀ x y : Point D, Joined (panel C) (develop C p) (r x) (r y) ∧
    pathDist C p (r x) (r y) ≤ pathDist D p x y

theorem Arc.short (h : Arc C p a z d γ) {s t : ℝ} (hs : s ∈ Set.Icc 0 d)
    (ht : t ∈ Set.Icc 0 d) :
    Joined (panel C) (develop C p) (γ s) (γ t) ∧ pathDist C p (γ s) (γ t) ≤ |s-t| := by
  rcases le_total s t with st|ts
  · obtain ⟨_,k⟩ := h.path s t hs.1 st ht.2
    rw [abs_of_nonpos (sub_nonpos.mpr st),neg_sub]
    exact ⟨k.joined,k.bound⟩
  · obtain ⟨_,k⟩ := h.path t s ht.1 ts hs.2
    rw [abs_of_nonneg (sub_nonneg.mpr ts)]
    exact ⟨k.reverse.joined,k.reverse.bound⟩

theorem Arc.retract (h : Arc C p a z d γ) (sub : Covers D C) (g : Solid D p)
    (full : d ≤ pathDist D p (sub.up (γ 0)) (sub.up (γ d))) :
    ∃ r, Retracts D C p r := by
  let u := sub.up (γ 0)
  let w := sub.up (γ d)
  let f := fun x => min (pathDist D p u x) d
  have rng (x : Point D) : f x ∈ Set.Icc 0 d :=
    ⟨le_min (g.travel.nn _ _) h.pos.le,min_le_right _ _⟩
  have exactAt {t : ℝ} (ht : t ∈ Set.Icc 0 d) : f (sub.up (γ t)) = t := by
    obtain ⟨_,k⟩ := h.path 0 t le_rfl ht.1 ht.2
    obtain ⟨_,j⟩ := h.path t d ht.1 ht.2 le_rfl
    have l : pathDist D p u (sub.up (γ t)) ≤ t-0 :=
      (sub.short (f:=id) k.joined).2.trans k.bound
    have r : pathDist D p (sub.up (γ t)) w ≤ d-t :=
      (sub.short (f:=id) j.joined).2.trans j.bound
    have sum := full.trans (g.travel.tri u (sub.up (γ t)) w)
    change d ≤ pathDist D p u (sub.up (γ t)) + pathDist D p (sub.up (γ t)) w at sum
    exact le_antisymm ((min_le_left _ _).trans (by linarith only [l]))
      (le_min (by linarith only [sum,r]) ht.2)
  refine ⟨γ ∘ f,?_,?_⟩
  · intro x hx
    obtain ⟨t,l,r,eq⟩ := h.onto ⟨x.val,hx⟩
    have z : sub.up (γ t) = x := by rw [eq];rfl
    have e : f x = t := z ▸ exactAt ⟨l,r⟩
    rw [Function.comp_apply,e,eq]
  · intro x y
    obtain ⟨k,r⟩ := h.short (rng x) (rng y)
    refine ⟨k,r.trans ?_⟩
    have v := g.travel.tri u y x
    have j := g.travel.tri u x y
    rw [g.travel.sym y x] at v
    have nn := g.travel.nn x y
    unfold f
    rw [abs_le]
    simp only [min_def]
    split_ifs <;> constructor <;> linarith

theorem Fan.retract (s : Fan p q F a b z d) : ∃ r, Retracts F (trim F q) p r := by
  obtain ⟨γ,h⟩ := s.along
  apply h.retract (trim_cover _ _) s.solid
  exact s.shortest h.first h.last (s.solid _ _)

end Oct.Marked
