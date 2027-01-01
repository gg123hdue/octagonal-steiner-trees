import OctLatticeLayout

/-!
A direct path formulation. Incidence routes and the full matrix of MST bottlenecks.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

/-- A route may visit a block precisely when its scale is at most the
threshold. A hop denotes the two edges terminal--block--terminal. -/
inductive Route (P : List Block) (a : ℝ) : Plane → Plane → Prop
  | refl (x : Plane) : Route P a x x
  | hop {x y : Plane} {b : Block} (member : b ∈ P) (level : b.scale ≤ a)
      (start : x ∈ b.sites) (finish : y ∈ b.sites) : Route P a x y
  | trans {x y z : Plane} : Route P a x y → Route P a y z → Route P a x z

def Covers (s : Finset Plane) (P : List Block) :=
  ∀ x, x ∈ s ↔ ∃ b ∈ P, x ∈ b.sites

def Routes (s : Finset Plane) (P : List Block) :=
  ∀ x ∈ s, ∀ y ∈ s, Route P (dist x y) x y

/-- The bipartite incidence graph has |s| + |P| vertices and 6|P| edges.
A separate connectivity hypothesis is redundant since the scale test
already gives a path between any two terminals. -/
structure Incidence (s : Finset Plane) (P : List Block) : Prop where
  cover : Covers s P
  rank : s.card + P.length = 6 * P.length + 1
  paths : Routes s P

/-- Binary tree decomposition without the geometric inequalities. -/
inductive Branches : Finset Plane → List Block → Prop
  | one (b : Block) : Branches b.sites [b]
  | glue {s l r : Finset Plane} {v : Plane} {P Q : List Block}
      (d : Divide s l r v) (left : Branches l P) (right : Branches r Q) :
      Branches s (P++Q)

variable {s l r : Finset Plane} {v x y : Plane} {A : Matrix}
    {P Q : List Block} {a c : ℝ} {b : Block}

theorem Route.rev (h : Route P a x y) : Route P a y x := by
  induction h with
  | refl => exact .refl _
  | hop m le u w => exact .hop m le w u
  | trans _ _ i j => exact j.trans i

theorem Route.mono (h : Route P a x y) (inc : ∀ b ∈ P, b ∈ Q) (le : a ≤ c) :
    Route Q c x y := by
  induction h with
  | refl => exact .refl _
  | hop m k u w => exact .hop (inc _ m) (k.trans le) u w
  | trans _ _ i j => exact i.trans j

theorem Route.lower (h : Route P a x y) (cover : Covers s P) (pos : 0 ≤ a) :
    level s x y ≤ a := by
  induction h with
  | refl x => exact ((ultra s).self x).trans_le pos
  | @hop x y b m k u w =>
    have inc : b.sites ⊆ s := fun z hz => (cover z).mpr ⟨b,m,hz⟩
    refine (restrict inc u w).trans ?_
    rw [b.level_eq _ u _ w,Block.threshold]
    split
    · exact pos
    exact k
  | trans _ _ i j => exact ((ultra s).tri _ _ _).trans (max_le i j)

theorem Route.inside (h : Route P a x y) (hx : x ∈ s)
    (sealed : ∀ b ∈ P, ∀ z ∈ b.sites, z ∈ s → b.sites ⊆ s) : y ∈ s := by
  induction h with
  | refl => exact hx
  | hop m _ u w => exact sealed _ m _ u hx w
  | trans _ _ i j => exact j (i hx)

theorem Covers.member (h : Covers s P) (m : b ∈ P) : b.sites ⊆ s :=
  fun x hx => (h x).mpr ⟨b,m,hx⟩

theorem Branches.cover (t : Branches s P) : Covers s P := by
  induction t with
  | one b =>
    intro x
    simp
  | @glue s l r v P Q d _ _ i j =>
    intro x
    rw [← d.cover,mem_union,i,j]
    simp only [List.mem_append,or_and_right,exists_or]

theorem Layout.tree (h : Layout s A P) : Branches s P := by
  induction h with
  | one b => exact .one b
  | join d _ _ _ a b => exact .glue d a b

theorem Layout.route (h : Layout s A P) :
    ∀ x ∈ s, ∀ y ∈ s, Route P (level s x y) x y := by
  induction h with
  | one b =>
    intro x hx y hy
    by_cases eq : x = y
    · subst y
      exact .refl x
    rw [b.level_eq _ hx _ hy,Block.threshold,ite_eq_right eq]
    exact .hop (by simp) le_rfl hx hy
  | @join s l r v A B P Q d t u test a b =>
    have h := d.valid t.tracks u.tracks test
    have cross (x : Plane) (hx : x ∈ l) (y : Plane) (hy : y ∈ r) :
        Route (P++Q) (level s x y) x y := by
      rw [d.cross h x hx y hy,d.project h _ hx _ d.both.1,
        d.flip.project h.flip _ d.both.2 _ hy]
      exact ((a _ hx _ d.both.1).mono (fun _ hb => List.mem_append_left _ hb)
        (le_max_left _ _)).trans ((b _ d.both.2 _ hy).mono
          (fun _ hb => List.mem_append_right _ hb) (le_max_right _ _))
    intro x hx y hy
    rcases d.either hx with i|i <;> rcases d.either hy with j|j

    · rw [d.project h _ i _ j]
      exact (a _ i _ j).mono (fun _ hb => List.mem_append_left _ hb) le_rfl
    · exact cross _ i _ j
    · rw [(ultra s).symm]
      exact (cross _ j _ i).rev
    rw [d.flip.project h.flip _ i _ j]
    exact (b _ i _ j).mono (fun _ hb => List.mem_append_right _ hb) le_rfl

theorem Layout.incidence (h : Layout s A P) : Incidence s P := by
  refine ⟨h.tree.cover,by have := h.size;omega,?_⟩
  intro x hx y hy
  exact (h.route x hx y hy).mono (fun _ hb => hb) (under hx hy)

theorem Layout.threshold (h : Layout s A P) (hx : x ∈ s) (hy : y ∈ s) (pos : 0 ≤ a) :
    Route P a x y ↔ A x y ≤ a := by
  rw [← h.tracks x hx y hy]
  exact ⟨fun u => u.lower h.tree.cover pos,fun k =>
    (h.route x hx y hy).mono (fun _ hb => hb) k⟩

end Assembly

end
end Oct.Lattice
