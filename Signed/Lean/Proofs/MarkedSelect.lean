import MarkedEquilibrium
import MotionChart

/-!
Selection of a trivalent smooth minimum in the concrete positive disk.
A strict octagonal cut gap is sufficient once the smoothing parameter
is large. No prior bound on the number of unmarked vertices is used.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Extremal Filter
open scoped Classical

theorem uncut_preimage {I J X : Type} [DecidableEq I] [DecidableEq J] [DecidableEq X]
    {d : X → X → ℝ} {label : I → X} {s : Finset J}
    {f : J → I} (inj : Function.Injective f) (u : Uncut d label (s.image f)) :
    Uncut d (label ∘ f) s := by
  intro i l r g
  let e : J ↪ I := ⟨f,inj⟩
  have k : Split (s.image f) (f i) (l.image f) (r.image f) := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [← image_union,g.join,image_insert]
    · have m := map_inter (f:=e) l r
      rw [g.joint,map_singleton,map_eq_image,map_eq_image] at m
      exact m.symm
    · rw [card_image_of_injective _ inj];exact g.two_left
    · rw [card_image_of_injective _ inj];exact g.two_right
  rw [← image_image,← image_image,← image_image]
  exact u k

variable {V : Type} [DecidableEq V] {T : Mesh V}
  {n : ℕ} {p : V → XY} {s : Finset V}

theorem select_smooth (hp : Positive T.faces (Mesh.placement p)) (many : 3 ≤ s.card)
    (u : Uncut (smDist T.faces p n) (asPoint T.faces) (s.image T.idx)) :
    ∃ K, SmoothNet (T.surface n p hp) s K := by
  have inj : Function.Injective T.idx := fun _ _ eq => congrArg Subtype.val eq
  obtain ⟨K,k⟩ := optimal_exists (sm_travel T.polygon p n) (sm_cont T.polygon p n)
    (s.image T.atLabel)
  exact ⟨K,k,uncut_preimage (f:=T.idx) (label:=asPoint T.faces) inj u,many⟩

theorem select_eventually (hp : Positive T.faces (Mesh.placement p)) (many : 3 ≤ s.card)
    (clear : Clear T.faces (s.image T.idx) p) :
    ∀ᶠ n in atTop, ∃ K, SmoothNet (T.surface n p hp) s K :=
  (sm_clear T.polygon clear).mono fun _ h => select_smooth hp many h

end Oct.Marked
