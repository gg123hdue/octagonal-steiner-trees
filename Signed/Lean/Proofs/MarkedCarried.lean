import BridgeFixedPrice
import MarkedRadius

/-!
A fixed signed type on an arbitrary subcomplex. The mark map is
allowed to repeat labels during a quotient step. The upper bound on
each test distance forces equality as soon as the component is joined.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Oct.Smooth
open Oct.Extremal (dev)
variable {M J V : Type} [DecidableEq V] {T : Mesh V} {A : Tree M J}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ}
  {D C : Complex V} {a : Option M → Label D} {f : Tree.Node M J → Point D}

abbrev gauge (D : Complex V) (p : V → XY) :=
  intrinsic (panel D) (Rounded.ofPlane 0 ∘ develop D (dev p))

structure Carried (A : Tree M J) (D : Complex V) (a : Option M → Label D) (p : V → XY)
    (t : ℝ) (l : M ⊕ J → ℝ) (f : Tree.Node M J → Point D) : Prop where
  mark : ∀ i, f (leaf i) = asPoint D (a i)
  coords : ∀ i, (develop D (dev p) (f i)).pt = A.nodePoint t l i
  chord : ∀ e, gauge D p (f (A.parent e)) (f (some e)) ≤ G 0 (A.diff t l e)

namespace Carried

theorem of_fixed {m : Option M ↪ V} {g : Tree.Node M J → T.Pt}
    (h : Fixed A T m p t l g) : Carried A T.faces (T.idx ∘ m) p t l g :=
  ⟨h.placed,h.coords,fun e => (h.chord e).le⟩

theorem diff (h : Carried A D a p t l f) (e : M ⊕ J) :
    (develop D (dev p) (f (some e))).pt - (develop D (dev p) (f (A.parent e))).pt =
      A.diff t l e := by rw [h.coords,h.coords,A.difference]

theorem gauge_eq (h : Carried A D a p t l f) (g : Solid D (dev p)) (e : M ⊕ J) :
    gauge D p (f (A.parent e)) (f (some e)) = G 0 (A.diff t l e) := by
  refine le_antisymm (h.chord e) ?_
  rw [← h.diff e,Rounded.G_sub_comm]
  exact ((g _ _).changeDev (Rounded.ofPlane 0 ∘ develop D (dev p))).chord

theorem to_fixed {m : Option M ↪ V} {g : Tree.Node M J → T.Pt}
    (h : Carried A T.faces (T.idx ∘ m) p t l g) : Fixed A T m p t l g :=
  ⟨h.mark none,fun i => h.mark (some i),h.coords,h.gauge_eq (T.polygon.solid _)⟩

theorem move (h : Carried A D a p t l f) {b : Option M → Label C}
    (r : Point D → Point C)
    (same : ∀ i, r (asPoint D (a i)) = asPoint C (b i))
    (eq : ∀ i, develop C (dev p) (r (f i)) = develop D (dev p) (f i))
    (short : ∀ e, gauge C p (r (f (A.parent e))) (r (f (some e))) ≤
      gauge D p (f (A.parent e)) (f (some e))) :
    Carried A C b p t l (r ∘ f) := by
  refine ⟨?_,?_,fun e => (short e).trans (h.chord e)⟩
  · intro i;rw [Function.comp_apply,h.mark,same]
  · intro i;rw [Function.comp_apply,eq,h.coords]

end Carried

structure Thread (D C : Complex V) (p : V → XY) : Prop where
  same : SameDisk D C (dev p)
  push : ∃ r : Point D → Point C,
    (∀ i, r (asPoint D i) = asPoint C (rename same.boundary.same i)) ∧
    (∀ x, develop C (dev p) (r x) = develop D (dev p) x) ∧
    ∀ x y, gauge C p (r x) (r y) ≤ gauge D p x y

theorem Thread.carry (w : Thread D C p) (h : Carried A D a p t l f) :
    ∃ g, Carried A C (rename w.same.boundary.same ∘ a) p t l g := by
  obtain ⟨r,label,eq,m⟩ := w.push
  exact ⟨_,h.move r (fun _ => label _) (fun _ => eq _) (fun _ => m _ _)⟩

end Oct.Marked
