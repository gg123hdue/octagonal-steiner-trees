import MarkedProjection

/-!
A continuous development-preserving section on the full simplex gives
a finite exact chord for every comparison distance additive on lines.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V E : Type*} [DecidableEq V] [PseudoMetricSpace E] {p : V → Plane} {f : Plane → E}
  {D : Complex V} {i j u v : V}

theorem chord_from_section {s : (V → ℝ) → V → ℝ} (c : Continuous s)
    (into : ∀ z ∈ simplex (vertices D), s z ∈ realization D)
    (val : ∀ z, evaluate p (vertices D) (s z) = evaluate p (vertices D) z)
    (fix : ∀ x : Point D, s x.val = x.val) (rail : Rail f) : chordal D p f := by
  intro x y
  let w := fun t => blend x.val y.val t
  let z := s ∘ w
  let C := fun i : Face D => z ⁻¹' simplex i.val
  have cont : Continuous w := by
    apply continuous_pi
    intro k
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have closed (i : Face D) : IsClosed (C i) := (closed_simplex i.val).preimage (c.comp cont)
  have cover (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ∃ i, t ∈ C i := by
    obtain ⟨a,ha,r⟩ := into (w t) (blend_simplex (simplex_point x) (simplex_point y) ht)
    exact ⟨⟨a,ha⟩,r⟩
  let g := develop D p
  let P := fun t => ∀ b : Point D, b.val = z t →
    ∃ l, Route (panel D) (f ∘ g) x b l (dist (f (g x)) (f (g b)))
  have along (b : Point D) (t : ℝ) (eq : b.val = z t) : g b = line (g x) (g y) t := by
    unfold g develop
    rw [eq,show z t = s (w t) from rfl,val]
    exact evaluate_blend p _ x.val y.val t
  have beginAt : P 0 := by
    intro b e
    have h : b=x := Subtype.ext (e.trans (by
      rw [show z 0 = s (w 0) from rfl,show w 0 = x.val by funext k;simp [w,blend],fix]))
    subst b
    rw [dist_self]
    exact ⟨[],.nil _⟩
  have endAt : P 1 := by
    apply across_interval C closed cover P beginAt
    intro t a ht ta ha i it ia pt b e
    let r : Point D := ⟨z t,i.val,i.property,it⟩
    have hb : b ∈ panel D i := by change b.val ∈ simplex i.val;rw [e];exact ia
    obtain ⟨l,k⟩ := pt r rfl
    have tail := Route.one (face:=panel D) (dev:=f ∘ g) (x:=r) (y:=b) i it hb
    have sum : dist (f (g x)) (f (g b)) = dist (f (g x)) (f (g r)) +
        dist ((f ∘ g) r) ((f ∘ g) b) := by
      simp only [Function.comp_apply,along r t rfl,along b a e]
      exact rail _ _ t a ht ta ha
    rw [sum]
    exact ⟨_,k.append tail⟩
  exact endAt y (by rw [show z 1 = s (w 1) from rfl,show w 1 = y.val by funext k;simp [w,blend],fix])

namespace ConvexPair

theorem chord (q : ConvexPair p i j u v) (rail : Rail f) : chordal (pairPatch i j u v) p f :=
  chord_from_section (project_cont p i j u v) (fun _ h => q.project_in h) q.value q.retract rail

theorem region_eq (q : ConvexPair p i j u v) :
    region (pairPatch i j u v) p = hull p (vertices (pairPatch i j u v)) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,simplex_point x,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,q.project_in hw⟩,q.value w⟩

end ConvexPair
end Oct.Marked
