import OctLatticeComplete
import BridgeSelect

/-!
No assumption of leaf order or bounded turning in the marked intrinsic alternative.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Wind hiding count
open Bridge.Rooted

namespace Developed
variable {V M J : Type} [DecidableEq V] [Fintype V] [DecidableEq M] [DecidableEq J]
    [Fintype M] [Fintype J] {A : Motion.Mesh V} {p : V → Vec}
    {T : Topology M J} {lift : Node M J → A.Pt} {home : Option M ≃ Label A.faces}
    {P : Pose T} {O : Vec} {u v : Limb M J}

    {U : Developed A.faces (Extremal.dev p)}

omit [DecidableEq M] [DecidableEq J] in
theorem winner (h : Installed P A p home lift O U u v) :
    Winner P U home u v lift O := by
  obtain ⟨g⟩ := U.lens A.polygon
  obtain ⟨W,hw⟩ := U.draw g h.regular h.minimal
  subst home
  exact h.winner ((W.flowers (U.follows h.regular h.mirror)).order (serial_injective U W.home))

omit [DecidableEq M] [DecidableEq J] in
theorem registered (h : Installed P A p home lift O U u v) : Registered P U home O :=
  (winner h).seated

theorem installed (h : Installed P A p home lift O U u v) :
    alpha * MST.price (Marked.wire A.faces (Extremal.dev p) id) Finset.univ <
        markedS A.faces (Extremal.dev p) Finset.univ ∨
    (markedS A.faces (Extremal.dev p) Finset.univ =
      alpha * MST.price (Marked.wire A.faces (Extremal.dev p) id) Finset.univ ∧
        RigidSix P U home u v) := by
  have many := h.many
  by_cases cheap : (∑ e, P.len e) ≤ alpha * (Fintype.card M:ℝ)
  · have den : (0:ℝ) < Fintype.card M :=
      by exact_mod_cast (show 0<Fintype.card M by omega)
    have hb : tariff P ≤ alpha := (div_le_iff₀ den).mpr cheap
    obtain ⟨t,mode,edge⟩ := U.unlimited h.regular h.unit h.minimal h.optimum many hb
      (registered h) h.pair h.anchor h.first
    have alt := h.pair.polygon (registered h).located h.anchor h.cherry many mode edge
      A.polygon h.unit (winner h).backing home.injective
      (by rw [all_marks];exact h.minimal) h.smaller
    dsimp only at alt
    rw [all_marks,Finset.card_univ] at alt
    exact alt
  · left
    rw [(winner h).price]
    exact (lt_of_not_ge cheap).trans_le h.minimal

end Developed

end
end Oct.Lattice
