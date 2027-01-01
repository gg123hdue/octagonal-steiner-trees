import OctLatticePaired
import BridgeEmbedding

/-!
A genuine embedded drawing from regular straight lifts and intrinsic minimality.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Wind hiding count
open Bridge.Rooted

namespace Developed
variable {V M J : Type} [DecidableEq V] {A : Motion.Mesh V} {p : V → Vec}
    {U : Developed A.faces (Extremal.dev p)} {T : Topology M J}
    {lift : Node M J → A.Pt} {g : U.Lens} {home : Option M ≃ Label A.faces}
    {P : Pose T} {O : Vec}

theorem linear_edge (U : Developed A.faces (Extremal.dev p))
    {x y : A.Pt} {γ : ℝ → A.Pt}
    (h : A.StraightEdge p x y γ) (ne : U.dev y-U.dev x ≠ 0) :
    U.Straight γ (U.dev y-U.dev x) := by
  refine ⟨ne,?_,?_⟩
  · intro s hs t ht
    have b : A.coords p (γ t) - A.coords p (γ s) =
        (t-s) • (A.coords p y-A.coords p x) := by
      rw [h.line t ht,h.line s hs]
      unfold Motion.mix
      module
    rw [U.dev_raw,U.dev_raw,U.dev_raw,U.dev_raw,← reflect_sub,← reflect_sub,
      ← reflect_smul]
    exact congrArg (reflect U.chart.reversed) b
  intro t ht i
  exact (h.clear t ht).1 i.val

theorem follows (U : Developed A.faces (Extremal.dev p))
    (h : Bridge.Rooted.Regular T A p home lift (P.world O))
    (mirror : P.ref=U.chart.reversed) (i : Node M J) :
    U.dev (lift i) = P.physical O i := by
  rw [U.dev_raw,← mirror]
  exact congrArg (reflect P.ref) (h.placed i)


theorem active (U : Developed A.faces (Extremal.dev p))
    (h : Bridge.Rooted.Regular T A p home lift (P.world O)) (e : M ⊕ J) :
    U.dev (lift (some e)) - U.dev (lift (T.parent e)) ≠ 0 := by
  have positive := P.positive e
  have m := P.measured O e
  rw [U.dev_raw,U.dev_raw,← reflect_sub]
  intro zero
  have a := congrArg N zero
  rw [N_reflect] at a
  change N (A.coords p (lift (some e)) - A.coords p (lift (T.parent e))) = _ at a
  rw [h.placed,h.placed] at a
  change N (P.world O (some e) - P.world O (T.parent e)) = _ at m
  rw [m] at a
  simp [N] at a
  exact positive.ne' a

variable [Fintype M] [Fintype J]

theorem draw [Finite V] (U : Developed A.faces (Extremal.dev p)) (g : U.Lens)
    (h : Bridge.Rooted.Regular T A p home lift (P.world O))
    (minimal : (∑ e, P.len e) ≤ Extremal.cost A.faces Finset.univ p) :
    ∃ W : Drawing g T lift, W.home = home := by
  obtain ⟨γ,emb,str,split⟩ := h.pieces minimal
  have part (e : M ⊕ J) : Nonempty (Line g (lift (T.parent e)) (lift (some e))
      (U.dev (lift (some e))-U.dev (lift (T.parent e))) (portion (γ e) 0 1)) := by
    obtain ⟨l,s⟩ := split e
    have a := U.linear_edge (str e) (U.active h e)
    have H := a.line_between g A.polygon s le_rfl le_rfl zero_lt_one
    rw [(str e).start,(str e).finish] at H
    exact H
  exact ⟨⟨A.polygon,home,h.labels,γ,emb,fun e => (str e).start,fun e => (str e).finish,
    fun e => Classical.choice (part e)⟩,rfl⟩

end Developed

end
end Oct.Lattice
