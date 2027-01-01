import OctLatticeTrace

/-!
Concatenating angular traces with a single common endpoint.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
namespace Wind

variable {a b c u v : Vec} {E F P Q : List Edge}

def points (E : List Edge) (v : Vec) := ∃ e ∈ E, v ∈ segment ℝ e.1 e.2

theorem points_append : points (E++F) v ↔ points E v ∨ points F v := by
  simp [points,or_and_right,exists_or]

theorem points_cons {e : Edge} :
    points (e::E) v ↔ v ∈ segment ℝ e.1 e.2 ∨ points E v := by
  simp [points,or_and_right,exists_or]

theorem points_mono (h : ∀ e ∈ E, e ∈ F) (u : points E v) : points F v := by
  obtain ⟨e,he,k⟩ := u
  exact ⟨e,h e he,k⟩

theorem clear (h : ∀ v, points E v → points F v → False) : DisjointArc E F := by
  intro e he f hf
  exact Set.disjoint_left.mpr (fun _ hv gv => h _ ⟨e,he,hv⟩ ⟨f,hf,gv⟩)

theorem Chain.append (h : Chain a b E) (k : Chain b c F) : Chain a c (E++F) := by
  induction h with
  | nil => exact k
  | cons _ ih => exact .cons (ih k)

theorem Gauge.Trace.append {V : Type} {D : Complex V} {p q : V → Vec}
    {G : Gauge D p q} {x y z w : Ray V} {m n h : ℕ}
    (left : G.Trace a b u x y m E F)
    (right : G.Trace b c v z w n P Q)
    (step : Step D p y.face y.v z.face z.v) (bend : Gauge.Bend y.v z.v h)
    (front : DisjointArc F ((b,v)::P)) (back : DisjointArc ((a,u)::E) P) :
    G.Trace a c u x w (m+h+n) (E++(b,v)::P) (((a,u)::E)++Q) := by
  induction left with
  | tip _ along =>
    rw [Nat.zero_add,List.nil_append,List.cons_append,List.nil_append]
    exact .cons along step bend right back
  | @cons a b d x i j k m l E F along t bend' lft clean ih =>
    have one : DisjointArc F ((d,v)::P) :=
      fun e he => front e (List.mem_cons_of_mem _ he)
    have two : DisjointArc ((b,x)::E) P :=
      fun e he => back e (List.mem_cons_of_mem _ he)
    have whole : DisjointArc [(a,b)] (E++(d,v)::P) := by
      intro e he f hf
      rcases List.mem_append.mp hf with q|q
      · exact clean e he f q
      · exact front e (by simp at he; simp [he]) f q
    rw [show m+l+h+n=m+(l+h+n) by omega,List.cons_append,List.cons_append]
    exact .cons along t bend' (ih right step bend one two) whole

end Wind

end
end Oct.Lattice
