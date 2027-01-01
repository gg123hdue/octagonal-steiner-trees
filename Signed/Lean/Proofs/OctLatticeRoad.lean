import OctLatticeDrawing

/-!
Simple node paths are lifted comparison routes, preserving each local bend.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Wind hiding count
open Bridge.Rooted
open Classical
namespace Developed.Drawing

variable {V M J : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {U : Developed D p} {T : Topology M J} {lift : Node M J → Point D}
    {g : U.Lens} (W : Drawing g T lift) {i j : Node M J} {e : M ⊕ J}

def exitRay (e : M ⊕ J) (i : Node M J) :=
  if i = T.parent e then (W.roads e).path.first else (W.roads e).back.first

include W in
theorem pair_ne (e : M ⊕ J) : some e ≠ T.parent e :=
  W.across_ne (e:=e) (.inl ⟨rfl,rfl⟩)

theorem starts (h : Across T e i j) :
    (W.exitRay e i).v = U.dev (lift j) - U.dev (lift i) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [exitRay,ite_eq_right (W.pair_ne e),(W.roads e).firstBack,Ray.rev]
    simp only [(W.roads e).last,neg_sub]
  rw [exitRay,ite_eq_left rfl,(W.roads e).first]

theorem arc_of (h : Across T e i j) :
    ∃ R : U.Route (lift i) (lift j), R.first = W.exitRay e i ∧
      R.last = (W.exitRay e j).rev ∧ R.Covered (W.land [i,j]) ∧ R.Turns g 0 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨(W.roads e).back,?_,?_,?_,(W.roads e).revZero⟩
    · rw [exitRay,ite_eq_right (W.pair_ne e)]
    · rw [exitRay,ite_eq_left rfl,(W.roads e).lastBack]
    · intro z hz
      obtain ⟨x,hx,e'⟩ := (W.roads e).revIncl z hz
      exact ⟨x,W.portion_in (e:=e) (by simp) (by simp) hx,e'⟩
  refine ⟨(W.roads e).path,?_,?_,?_,(W.roads e).zero⟩
  · rw [exitRay,ite_eq_left rfl]
  · rw [exitRay,ite_eq_right (W.pair_ne e),(W.roads e).firstBack]
    simp [Ray.rev]
  · intro z hz
    obtain ⟨x,hx,e'⟩ := (W.roads e).incl z hz
    exact ⟨x,W.portion_in (e:=e) (by simp) (by simp) hx,e'⟩

theorem road {rule : Rule M J} {e f : M ⊕ J} {l : List (Node M J)} {n : ℕ}
    (path : Road T rule i e f j n l) (nd : ((i::l)++[j]).Nodup) :
    ∃ R : U.Route (lift i) (lift j), R.first = W.exitRay e i ∧
      R.last = (W.exitRay f j).rev ∧ R.Covered (W.land ((i::l)++[j])) ∧
      (rule = Corners T (fun x => U.dev (lift x)) → R.Turns g n) := by
  induction path with
  | one h =>
    obtain ⟨R,a,b,u,v⟩ := W.arc_of h
    exact ⟨R,a,b,u,fun _ => v⟩
  | @cons e f k i j w m n l edge corner tail ih =>
    obtain ⟨hi,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨P,a,b,u,v⟩ := W.arc_of edge
    obtain ⟨Q,c,d,r,t⟩ := ih rest
    have meet : P.Meets Q := by
      apply P.join_at Q W.polygon u r
      intro z x y
      refine W.intersection (i:=joint w) ?_ x y
      intro p hp hq
      simp at hp
      rcases hp with rfl|h
      · exact (hi hq).elim
      exact h
    refine ⟨P.join Q meet,a,d,P.join_covered Q meet u r
      (W.monotone (by intro h g; simp at g; simp;tauto))
      (W.monotone (by intro h g; exact List.mem_cons_of_mem _ g)),?_⟩
    intro check
    obtain ⟨z,adj⟩ := tail.start
    have bend : Gauge.Bend P.last.v Q.first.v m := by
      rw [b,c,Ray.rev]
      simp only [W.starts edge.rev,W.starts adj,neg_sub]
      rw [check] at corner
      exact corner _ _ edge adj
    simpa using P.join_turns Q meet (W.tip_free w) v (t check) bend

end Developed.Drawing

end
end Oct.Lattice
