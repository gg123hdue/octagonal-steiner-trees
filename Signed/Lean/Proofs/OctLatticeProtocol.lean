import OctLatticeRestore

/-!
Terminal-to-disk and rigid-to-terminal conversions with the actual leaf assignment.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

variable {s : Finset Plane} {V : Type} [DecidableEq V] {D : Complex V}
    {p : V → Plane} {m : ↥s → Label D}

/-- In the list-level representation of a plane tree, every two represented
nodes are linked by the actual edge list. -/
theorem paths {P : List Plane} {K : List (Plane × Plane)} (t : PlaneTree P K) :
    ∀ x ∈ P, ∀ y ∈ P, Linked K x y := by
  induction t with
  | root x =>
    intro a ha b hb
    rw [List.mem_singleton.mp ha,List.mem_singleton.mp hb]
    exact Linked.self _ _
  | @grow P K x _ hx y ih =>
    have hub (z : Plane) (hz : z ∈ y::P) : Linked ((x,y)::K) x z := by
      rcases List.mem_cons.mp hz with rfl|f
      · exact linked_edge (List.mem_cons_self ..)
      exact (ih _ hx _ f).mono (fun _ h => List.mem_cons_of_mem _ h)
    exact fun a ha b hb => (hub a ha).symm.trans (hub b hb)

theorem connected {P : List Plane} {K : List (Plane × Plane)}
    (h : Straight (Subtype.val : ↥s → Plane) P K) : Network s K :=
  fun x hx y hy => paths h.tree x (h.sites ⟨x,hx⟩) y (h.sites ⟨y,hy⟩)

/-- Original minimizing plane tree, its own lift, and the exact disk profile,
with all names retained in the original order. -/
theorem Uncut.witness (u : Uncut s) (e : Exact s) (two : 2 ≤ s.card) :
    ∃ (P : List Plane) (K : List (Plane × Plane)) (D : Complex (Copy (Nodes ↥s))), ∃ p m L,
      Straight (Subtype.val : ↥s → Plane) P K ∧
      Network s K ∧ weight dist K = steiner dist s ∧
      Comparison (Subtype.val : ↥s → Plane) (weight dist K) D p m L ∧
      Profile s D p m := by

  have many := e.many two
  obtain ⟨P,K,t,w⟩ := u.straight (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨D,p,m,L,g⟩ := t.lift ⟨x,hx⟩
  exact ⟨P,K,D,p,m,L,t,connected t,le_antisymm w (steiner_le travel (connected t)),
    g,profile g e w⟩

/-- Any prescribed enumeration, including a signed-tree leaf enumeration, is
transported point by point. There is no boundary-order assertion here. -/
theorem Profile.order (h : Profile s D p m) {I : Type} [Fintype I] (f : I ≃ ↥s) :
    ∃ g : I ↪ Label D, univ.image g = univ.image m ∧
      (∀ i, g i = m (f i)) ∧ (∀ i, p (g i).val = (f i).val) ∧
      ∀ i j, MST.bottle (labelDist D p) (g i) (g j) = level s (f i).val (f j).val := by
  let g : I ↪ Label D := ⟨m ∘ f,h.marks.comp f.injective⟩
  refine ⟨g,?_,fun _ => rfl,fun i => h.places (f i),fun i j => h.levels (f i) (f j)⟩
  change univ.image (m ∘ f) = _
  rw [← image_image,image_univ_of_surjective f.surjective]

/-- The signed unit result can be used with an arbitrary assignment of model
vertices to the marked labels. No ordering hypothesis is added. -/
theorem restored_marks {M J : Type} [Fintype M] [Fintype J]
    {T : Motion.Tree M J} {z : Bridge.Rooted.Node M J → ℝ × ℝ}

    (a : Option M → Label D) (h : Bridge.Rooted.Rigid T z) (v : ℝ × ℝ)
    {t : ℝ} (pos : 0 < t) (eq : ∀ i, (p (a i).val).pt = v + t • z (Bridge.Rooted.leaf i)) :
    Single ((univ.image a).image (fun j => p j.val)) := by
  obtain ⟨b,_,sites,_⟩ := restore h v pos
  refine ⟨b,?_⟩
  rw [sites,image_image]
  exact congrArg (fun f => univ.image f)
    (show (fun i => restored z v t (Bridge.Rooted.leaf i)) =
      (fun j : Label D => p j.val) ∘ a from funext fun i => Plane.ext (eq i).symm)

end Assembly

end
end Oct.Lattice
