import MarkedLens
import MarkedPassage
import MarkedStay
import MarkedProject

/-! The zero-seam alternative for arbitrary terminal counts. Positive
pendant lengths and optimality exclude the joint from every open arm
and every branch node, so exactly one side is needed. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {D B L R : Complex V} {p : V → XY} {z : V} {A : Tree M J}
  {a : Option M → Label D} {b : Option M → Label B}
  {s : ℝ} {l : M ⊕ J → ℝ} {f : Tree.Node M J → Point D}

theorem Earned.home (w : Earned A D a p s l) (g : Solid D (dev p)) (k : Solid B (dev p))
    (u : Carried A D a p s l f) (sub : B ⊆ D)
    (r : Point D → Point B) (marks : ∀ i, r (asPoint D (a i)) = asPoint B (b i))
    (short : ∀ x y, gauge B p (r x) (r y) ≤ gauge D p x y)
    (zero : ∀ i, pathDist D (dev p) (f i) (includePoint sub (r (f i))) ≤ 0) :
    Earned A B b p s l ∧ Passage D B p a b := by
  have h : Passage D B p a b := by
    refine Passage.via g (includeLabel sub)
      (fun i j => ((covers_sub sub).short (f:=id) (k (asPoint B i) (asPoint B j))).2)
      (fun i j => ((covers_sub sub).short (f:=Rounded.ofPlane 0)
        ((k (asPoint B i) (asPoint B j)).changeDev _)).2) ?_
    intro i
    have d := zero (leaf i)
    rw [u.mark,marks] at d
    exact le_antisymm d (g.travel.nn _ _)
  exact ⟨(w.project g k u sub r marks short zero (w.value.trans
    (mul_le_mul_of_nonneg_left (h.price g k) alpha_pos.le))).1,h⟩

theorem Seam.choose (h : Seam L R (dev p) z) (many : 2 ≤ Fintype.card M)
    (g : Safe L p) (k : Safe R p) (ok : Safe (L ∪ R) p) (tips : Tips A l)
    {m : Option M → Label (L ∪ R)} (d : Earned A (L ∪ R) m p s l) :
    (Earned A L (h.leftLabel ∘ m) p s l ∧ Passage (L ∪ R) L p m (h.leftLabel ∘ m)) ∨
    (Earned A R (h.rightLabel ∘ m) p s l ∧ Passage (L ∪ R) R p m (h.rightLabel ∘ m)) := by
  obtain ⟨F,u⟩ := d.witness
  have choice := h.stay g.solid k.solid many A F (d.fork_off ok u tips h.joint)
    (fun e => d.no_cross ok u h.joint e)
  rcases choice with left|right
  · refine Or.inl (d.home ok.solid g.solid u subset_union_left h.leftPoint
      (fun _ => (h.fixes _).1) ?_ ?_)
    · intro x y
      exact (le_add_of_nonneg_right (k.solid.test.nn _ _)).trans
        (h.gauge_split g.solid k.solid x y)
    · exact fun i => (h.residual g.solid k.solid (F i)).1.trans_eq (left i)
  · refine Or.inr (d.home ok.solid k.solid u subset_union_right h.rightPoint
      (fun _ => (h.fixes _).2) ?_ ?_)
    · intro x y
      exact (le_add_of_nonneg_left (g.solid.test.nn _ _)).trans
        (h.gauge_split g.solid k.solid x y)
    · exact fun i => (h.residual g.solid k.solid (F i)).2.trans_eq (right i)

theorem Seam.safe (h : Seam L R (dev p) z) (g : Safe L p) (k : Safe R p) : Safe (L ∪ R) p := by
  refine ⟨h.solid g.solid k.solid,?_⟩
  intro S
  refine (mul_le_mul_of_nonneg_left (h.price g.solid k.solid id S) alpha_pos.le).trans ?_
  rw [mul_add]
  exact (add_le_add (g.bound _) (k.bound _)).trans (h.steiner g.solid k.solid S)

end Oct.Marked
