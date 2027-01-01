import MarkedFiber

/-!
The quotient by a boundary zero side preserves the estimates needed for
strict violations. The difficult inequality is for the comparison norm.
Lift an arbitrary route of the contracted complex to the original one,
with the original endpoints prescribed. A change of preimage in the
middle costs zero by the fibre calculation.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical

theorem proxy_mass {I : Type*} [DecidableEq I] {B : I → I → ℝ}
    (h : MST.Ultra B) (S T : Finset I) (near : ∀ x ∈ S, ∃ y ∈ T, B x y = 0) :
    MST.mass B S ≤ MST.mass B T := by
  apply le_trans (MST.mass_mono h (show S ⊆ S ∪ T from subset_union_left))
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S _ ih =>
    obtain ⟨y,hy,eq⟩ := near x (mem_insert_self _ _)
    rw [insert_union,MST.mark_duplicate h (mem_union_right S hy) eq]
    exact ih (fun i hi => near i (mem_insert_of_mem hi))

theorem price_surjective {I J : Type*} [DecidableEq I] [DecidableEq J]
    {d : I → I → ℝ} {e : J → J → ℝ} (u : I → J) (surj : Function.Surjective u)
    (s : ∀ x y, d x y = d y x) (s' : ∀ x y, e x y = e y x)
    (diag : ∀ i, e i i = 0) (nn : ∀ x y, 0 ≤ d x y)
    (step : ∀ x y, d x y ≤ e (u x) (u y)) (A : Finset I) :
    MST.price d A ≤ MST.price e (A.image u) := by
  choose v eq using surj
  have rev (x y : J) : d (v x) (v y) ≤ e x y := by simpa only [eq] using step (v x) (v y)
  apply le_trans _ (MST.price_map s' s v rev (A.image u))
  apply proxy_mass (MST.bottle_ultra s)
  intro x hx
  refine ⟨v (u x),mem_image_of_mem _ (mem_image_of_mem _ hx),?_⟩
  have bound := (MST.bottle_edge (nn x (v (u x)))).trans (step _ _)
  rw [eq,diag] at bound
  exact le_antisymm bound (MST.bottle_nonneg _ _ _)

variable {V E : Type*} [DecidableEq V] [PseudoMetricSpace E]
  {D L R : Complex V} {p : V → Plane} {i j v : V} {α : ℝ} {m : ℕ} {f : Plane → E}

theorem fuse_onto (D : Complex V) (i j : V) : Function.Surjective (fuseLabel D i j) := by
  rintro ⟨x,hx⟩
  rw [vertices_relabel] at hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  exact ⟨⟨k,hk⟩,rfl⟩

theorem fuse_forward (ij : i ≠ j) (zero : p i=p j) (x y : Point D)
    (reach : Joined (panel D) (develop D p) x y) :
    pathDist (relabel D (fuse i j)) p (fusePoint D ij x) (fusePoint D ij y) ≤
      pathDist D p x y := by
  have step (a : Face D) (x y : Point D) (hx : x ∈ panel D a) (hy : y ∈ panel D a) :
      ∃ l, Route (panel (relabel D (fuse i j))) (develop (relabel D (fuse i j)) p)
        (fusePoint D ij x) (fusePoint D ij y) l (dist (develop D p x) (develop D p y)) := by
    rw [← fuse_dev ij zero x,← fuse_dev ij zero y]
    exact ⟨[⟨_,mem_image_of_mem _ a.property⟩],.one _ (fuse_simplex ij hx) (fuse_simplex ij hy)⟩
  exact (reach.short_map (fusePoint D ij) (fun a x y hx hy => by
    obtain ⟨_,r⟩ := step a x y hx hy
    exact ⟨r.joined,r.bound⟩)).2

namespace Weld

theorem lift_route (h : Weld D p i j v L R)
    {x y : Point (relabel D (fuse i j))} {l : List (Face (relabel D (fuse i j)))} {c : ℝ}
    (r : Route (panel (relabel D (fuse i j))) (f ∘ develop (relabel D (fuse i j)) p) x y l c)
    {a b : Point D} (ea : fusePoint D h.ne.1 a=x) (eb : fusePoint D h.ne.1 b=y) :
    ∃ k, Route (panel D) (f ∘ develop D p) a b k c := by
  induction r generalizing a b with
  | nil => exact h.zero_link f (ea.trans eb.symm)
  | @step x z y l c t hx hz _ ih =>
    obtain ⟨s,hs,e⟩ := mem_image.mp t.property
    have lift (w : Point (relabel D (fuse i j))) (hw : w ∈ panel _ t) :
        ∃ u : Point D, u.val ∈ simplex s ∧ fusePoint D h.ne.1 u = w := by
      change w.val ∈ simplex t.val at hw
      rw [← e] at hw
      obtain ⟨q,hq,eq⟩ := fuse_preimage h.ne.1 hw
      exact ⟨⟨q,s,hs,hq⟩,hq,Subtype.ext eq⟩
    obtain ⟨u,hu,eu⟩ := lift x hx
    obtain ⟨w,hw,ew⟩ := lift z hz
    obtain ⟨_,j₁⟩ := h.zero_link f (ea.trans eu.symm)
    obtain ⟨_,j₂⟩ := ih ew eb
    have mid := Route.one (face:=panel D) (dev:=f ∘ develop D p) (x:=u) (y:=w)
      ⟨s,hs⟩ hu hw
    have all := j₁.append (mid.append j₂)
    rw [zero_add] at all
    simp only [Function.comp_apply,← eu,← ew,fuse_dev h.ne.1 h.zero]
    exact ⟨_,all⟩

theorem collapse (h : Weld D p i j v L R) (g : Solid (relabel D (fuse i j)) p)
    (nn : 0 ≤ α) (bad : Violation D p f α m) :
    Violation (relabel D (fuse i j)) p f α m := by
  let B := relabel D (fuse i j)
  let u := fuseLabel D i j
  have step (x y : Label D) : wire D p f x y ≤ wire B p f (u x) (u y) := by
    apply ((g (asPoint B (u x)) (asPoint B (u y))).changeDev (f ∘ develop B p)).lower
    intro l c r
    obtain ⟨_,q⟩ := h.lift_route r (fuse_mark h.ne.1 x) (fuse_mark h.ne.1 y)
    exact q.bound
  obtain ⟨A,n,lt⟩ := bad
  have price := price_surjective u (fuse_onto D i j) (h.disk.wire_sym p f) (g.wire_sym f)
    (fun _ => intrinsic_self _ _ _)
    (fun x y => ((h.disk.joined p (asPoint D x) (asPoint D y)).changeDev (f ∘ develop D p)).nonneg)
    step A
  obtain ⟨K,net,c⟩ := (h.disk.solid p).minimum A
  have proj := g.project_net A net (fuse_mark h.ne.1)
  refine ⟨A.image u,card_image_le.trans n,lt_of_le_of_lt (proj.trans ?_)
    (lt_of_lt_of_le lt (mul_le_mul_of_nonneg_left price nn))⟩
  rw [← c]
  exact weight_mono _ _ fun _ _ => fuse_forward _ h.zero _ _ (h.disk.joined p _ _)

end Weld
end Oct.Marked
