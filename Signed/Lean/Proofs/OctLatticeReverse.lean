import OctLatticeLine

/-!
Traces of a subdivided straight arm in both directions, with the same end faces.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Wind hiding count
open Bridge.Rooted (Split)

namespace Developed
variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {U : Developed D p} {g : U.Lens}

/-- Both orientations refer to the very same end panels. -/
structure Line (g : U.Lens) (x y : Point D) (v : Vec) (A : Set (Point D)) where
  path : U.Route x y
  back : U.Route y x
  first : path.first.v = v
  last : path.last.v = v
  firstBack : back.first = path.last.rev
  lastBack : back.last = path.first.rev
  incl : path.Covered A
  revIncl : back.Covered A
  zero : path.Turns g 0
  revZero : back.Turns g 0

namespace Line
variable {x y z : Point D} {v : Vec} {A B C : Set (Point D)}

def reverse (L : Line g x y v A) : Line g y x (-v) A where
  path := L.back
  back := L.path
  first := by rw [L.firstBack]; exact congrArg Neg.neg L.last
  last := by rw [L.lastBack]; exact congrArg Neg.neg L.first
  firstBack := by simp [L.lastBack,Ray.rev]
  lastBack := by simp [L.firstBack,Ray.rev]
  incl := L.revIncl
  revIncl := L.incl
  zero := L.revZero
  revZero := L.zero

def combine (d : Polygon D) (u : FreePoint y)
    (P : Line g x y v A) (Q : Line g y z v B)
    (touch : ∀ x ∈ A, x ∈ B → x = y)
    (ac : A ⊆ C) (bc : B ⊆ C) : Line g x z v C := by
  have m := P.path.join_at Q.path d P.incl Q.incl touch
  have r := Q.back.join_at P.back d Q.revIncl P.revIncl (fun z h e => touch z e h)
  refine ⟨P.path.join Q.path m,Q.back.join P.back r,P.first,Q.last,Q.firstBack,P.lastBack,
    P.path.join_covered Q.path m P.incl Q.incl ac bc,
    Q.back.join_covered P.back r Q.revIncl P.revIncl bc ac,?_,?_⟩
  · exact P.path.join_turns Q.path (k:=0) m u P.zero Q.zero
      (.inl ⟨rfl,P.last.trans Q.first.symm,P.path.y.nonzero⟩)
  · exact Q.back.join_turns P.back (k:=0) r u Q.revZero P.revZero
      (.inl ⟨rfl,by rw [Q.lastBack,P.firstBack]; exact congrArg Neg.neg (Q.first.trans P.last.symm),
        Q.back.y.nonzero⟩)

def single (d : Polygon D) (g : U.Lens) {f : Face D}
    (h : U.Leg x y ⟨f.val,v⟩)
    (cover : ∀ z ∈ segment ℝ (U.output x) (U.output y), ∃ w ∈ A, U.output w = z) :
    Line g x y v A := by
  refine ⟨Route.single d h,Route.single d h.reverse,rfl,rfl,rfl,rfl,?_,?_,
    Route.single_turns d h g,Route.single_turns d h.reverse g⟩
  · intro z hz
    exact cover z ((points_cons.mp hz).resolve_right (by simp [points,Route.single]))
  intro z hz
  apply cover
  rw [segment_symm]
  exact (points_cons.mp hz).resolve_right (by simp [points,Route.single])

end Line

theorem Straight.line_between {γ : ℝ → Point D} {v : Vec}
    (S : U.Straight γ v) (g : U.Lens) (d : Polygon D)
    {a c : ℝ} {l : List (ℝ × ℝ × Face D)} (h : Split γ a c l)
    (lo : 0 ≤ a) (hi : c ≤ 1) (ac : a<c) :
    Nonempty (Line g (γ a) (γ c) v (portion γ a c)) := by
  induction h with
  | nil => exact (lt_irrefl _ ac).elim
  | @cons a b c f l inc sub tail ih =>
    have st : b ≤ c := tail.le
    have left : U.Leg (γ a) (γ b) ⟨f.val,v⟩ :=
      ⟨f.property,sub _ ⟨le_rfl,inc.le⟩,sub _ ⟨inc.le,le_rfl⟩,S.nz,
        b-a,sub_pos.mpr inc,S.line _ ⟨lo,ac.le.trans hi⟩ _ ⟨lo.trans inc.le,st.trans hi⟩⟩
    let P := Line.single (f:=f) (A:=portion γ a b) d g left
      (fun _ h => S.segment_cover g lo (st.trans hi) inc sub h)
    rcases st.eq_or_lt with h|h
    · subst c; exact ⟨P⟩
    obtain ⟨Q⟩ := ih (lo.trans inc.le) hi h
    have mid := S.free b ⟨lo.trans_lt inc,h.trans_le hi⟩
    exact ⟨Line.combine d mid P Q (S.cut lo hi)
      (Set.image_mono (Set.Icc_subset_Icc le_rfl h.le))
      (Set.image_mono (Set.Icc_subset_Icc inc.le le_rfl))⟩

end Developed

end
end Oct.Lattice
