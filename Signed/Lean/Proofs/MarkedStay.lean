import MarkedGates

/-! Connectedness of the non-terminal part transfers a side choice
to all vertices, including the terminal leaves. There is no ordering
assumption on the leaves or their developed positions. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal
variable {V M J : Type} [DecidableEq V] {D L R : Complex V} {p : V → XY} {z : V}
  {A : Tree M J} {j : J}

def NoVia {X : Type} (d : X → X → ℝ) (x w y : X) :=
  0 < d x w → 0 < d w y → d x w + d w y ≤ d x y → False

theorem NoVia.swap {X : Type} {d : X → X → ℝ} {x y w : X}
    (n : NoVia d x w y) (g : Travel d) : NoVia d y w x := by
  intro a b hit
  rw [g.sym y w,g.sym w x,g.sym y x,add_comm] at hit
  exact n (b.trans_eq (g.sym _ _)) (a.trans_eq (g.sym _ _)) hit

theorem cascade (h : Heads A j) (P : Tree.Node M J → Prop) (start : P (joint j))
    (hop : ∀ k e v, Across A e (joint k) v → P (joint k) → P v) : ∀ v, P v := by
  have branches (n : ℕ) : ∀ b : J, A.depth (.inr b) < n → P (joint b) := by
    induction n with
    | zero => intro b hb;omega
    | succ n ih =>
      intro b hb
      obtain ⟨t,ht⟩ := A.outgoing.surjective (.inr b)
      rcases t with _|⟨k,d⟩
      · rw [show A.outgoing none = .inr j from h] at ht
        rw [←Sum.inr.inj ht]
        exact start
      · have child : A.child k d = .inr b := ht
        have lt : A.depth (.inr k) < A.depth (.inr b) := by rw [←child];exact A.step _ _
        exact hop k (.inr b) (joint b) (.inr ⟨(parent_iff A _ _).mpr ⟨d,child⟩,rfl⟩)
          (ih k (by omega))
  have at_joint (k : J) := branches (A.depth (.inr k)+1) k (by omega)
  have at_leaf (i : Option M) := hop _ _ _ (h.across i).rev (at_joint _)
  rintro (_|e)
  · exact at_leaf none
  rcases e with i|k
  · exact at_leaf (some i)
  · exact at_joint k

namespace Seam

theorem stay_left (h : Seam L R (dev p) z) (g : Solid L (dev p)) (k : Solid R (dev p))
    {x y : Point (L ∪ R)} (pos : 0 < pathDist (L ∪ R) (dev p) x (asPoint _ h.joint))
    (no : NoVia (pathDist (L ∪ R) (dev p)) x (asPoint _ h.joint) y)
    (hx : h.radiusR x = 0) : h.radiusR y = 0 := by
  by_contra out
  have zero := (h.either g k y).resolve_right out
  apply no pos _ (h.crossing g k _ _ hx zero)
  rw [(h.solid g k).travel.sym,h.distance_joint g k,zero,zero_add]
  exact (k.travel.nn _ _).lt_of_ne (Ne.symm out)

theorem stay_right (h : Seam L R (dev p) z) (g : Solid L (dev p)) (k : Solid R (dev p))
    {x y : Point (L ∪ R)} (pos : 0 < pathDist (L ∪ R) (dev p) x (asPoint _ h.joint))
    (no : NoVia (pathDist (L ∪ R) (dev p)) x (asPoint _ h.joint) y)
    (hx : h.radiusL x = 0) : h.radiusL y = 0 := by
  by_contra out
  have zero := (h.either g k y).resolve_left out
  have glob := (h.solid g k).travel
  apply (no.swap glob) _ (pos.trans_eq (glob.sym _ _)) (h.crossing g k _ _ zero hx)
  rw [h.distance_joint g k,zero,add_zero]
  exact (g.travel.nn _ _).lt_of_ne (Ne.symm out)

theorem stay [Fintype M] [Fintype J] (h : Seam L R (dev p) z) (g : Solid L (dev p))
    (k : Solid R (dev p)) (many : 2 ≤ Fintype.card M) (A : Tree M J)
    (f : Tree.Node M J → Point (L ∪ R))
    (pos : ∀ i, 0 < pathDist (L ∪ R) (dev p) (f (Oct.Bridge.Rooted.joint i)) (asPoint _ h.joint))
    (no : ∀ e, NoVia (pathDist (L ∪ R) (dev p)) (f (A.parent e)) (asPoint _ h.joint) (f (some e))) :
    (∀ v, h.radiusR (f v) = 0) ∨ (∀ v, h.radiusL (f v) = 0) := by
  have via (i e v) (a : Across A e (Oct.Bridge.Rooted.joint i) v) :
      NoVia (pathDist (L ∪ R) (dev p)) (f (Oct.Bridge.Rooted.joint i)) (asPoint _ h.joint) (f v) := by
    rcases a with ⟨s,t⟩|⟨s,t⟩
    · rw [s,t];exact (no e).swap (h.solid g k).travel
    · rw [s,t];exact no e
  obtain ⟨j,head⟩ := station_exists A many
  rcases h.either g k (f (Oct.Bridge.Rooted.joint j)) with r|l
  · exact Or.inr (cascade head (fun v => h.radiusL (f v)=0) r
      (fun i e v a => h.stay_right g k (pos i) (via i e v a)))
  · exact Or.inl (cascade head (fun v => h.radiusR (f v)=0) l
      (fun i e v a => h.stay_left g k (pos i) (via i e v a)))

end Seam
end Oct.Marked
