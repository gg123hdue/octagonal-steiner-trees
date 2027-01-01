import OctLatticeSeparation

/-!
The turning of a simple polygonal open arc by telescoping the secant grid.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

namespace Wind
/-- A nonempty open path, storing all edges except the first and
all except the last. Avoid adjacent folds and all nonadjacent contacts. -/
inductive Arc : Vec → Vec → Vec → Vec → ℤ → List Edge → List Edge → Prop
  | tip (a b : Vec) (ne : a ≠ b) : Arc a b (b-a) (b-a) 0 [] []
  | cons {a b c u v : Vec} {d : ℤ} {E F : List Edge}
      (p : Arc b c u v d E F)
      (start : OpenTurn (b-a) u)
      (simple : DisjointArc [(a,b)] E) :
      Arc a c (b-a) v (count (b-a) u+d) ((b,b+u)::E) ((a,b)::F)

variable {a b c u v : Vec} {d : ℤ} {E F : List Edge}

theorem Arc.paths (h : Arc a b u v d E F) : Chain (a+u) b E ∧ Chain a (b-v) F := by
  induction h with
  | tip x y _ =>
    rw [show x+(y-x)=y by abel,show y-(y-x)=x by abel]
    exact ⟨.nil _,.nil _⟩
  | @cons a b c u v d E F _ _ _ ih =>
    rw [show a+(b-a)=b by abel]
    exact ⟨.cons ih.1,.cons ih.2⟩

theorem Arc.index (h : Arc a b u v d E F) : d = view a E + view b F := by
  induction h with
  | tip => simp [view]
  | @cons a b c u v d E F p turn clean ih =>
    have grid := (Chain.cons (a:=a) (Chain.nil b)).grid p.paths.1 clean.separate
    have ang : count (b-a) u = see a (b,b+u) + see (b+u) (a,b) := by
      change _ = count (b-a) (b+u-a) + count (a-(b+u)) (b-(b+u))
      rw [see_reverse a b (b+u),show b+u-b=u by abel,show b+u-a=b-a+u by abel]
      exact (split_sum turn).symm
    simp only [view,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons] at grid ih ⊢
    omega

theorem Arc.rotation (h : Arc a b u v d E F) (l : Visible a E) (r : Visible b F) :
    d + count (b-a) u + count (-v) (a-b) = 0 := by
  have s := h.paths.1.visible l
  have t := h.paths.2.visible r
  rw [show a+u-a=u by abel] at s
  rw [show b-v-b= -v by abel] at t
  rw [h.index,s,t,antisymm u (b-a),antisymm (a-b) (-v)]
  ring

end Wind

end
end Oct.Lattice
