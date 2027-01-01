import MarkedCalibration
import MarkedEnter

/-!
The chain from a to z is shortest even among paths in the whole fan.
Induction starts at the terminal z and propagates a lower bound into
the leading triangle across its first point of contact.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Lattice
variable {V : Type*} [DecidableEq V] {F : Complex V} {p : V → Plane}
  {q a b z : V} {d : ℝ}

theorem develop_dirac {x : Point F} (p : V → Plane) (e : x.val = dirac a) :
    develop F p x = p a := by
  have k : a ∈ vertices F := (dirac_hits a).mp (e ▸ x.property)
  rw [develop,e,vertex_eval p k]

namespace Fan

theorem calibrated (s : Fan p q F a b z d) :
    ∃ φ, Advance (p a) (p b) φ ∧
    ∀ {x y : Point F}, x.val = dirac z → y.val ∈ simplex (tri q a b) →
      ∀ {l : List (Face F)} {c : ℝ}, Route (panel F) (develop F p) x y l c →
        d + dot φ ((p a).pt-(develop F p y).pt) ≤ c := by
  induction s with
  | @one a b k =>
    obtain ⟨φ,h⟩ := advance_exists (p a) (p b)
    refine ⟨φ,h,?_⟩
    intro x y e _ l c r
    have le := (h.bound _ _).trans r.chord
    rw [develop_dirac p e] at le
    have v := h.2
    simp only [dot_sub] at le v ⊢
    linarith
  | @more F a b c z d pos bend fresh tail ih =>
    obtain ⟨ψ,h,old⟩ := ih
    obtain ⟨φ,k,sup⟩ := h.backward pos tail.head.area bend
    refine ⟨φ,k,?_⟩
    intro x y e f l w r
    have hx : x.val ∈ realization F := by rw [e];exact tail.end_point
    obtain ⟨u,hu,l',w',path,cost⟩ := r.enter (Subset.refl _) hx f
    obtain ⟨t,nn,atSpoke⟩ := tail.spoke fresh hu
    have contact : u.val ∈ simplex (tri q b c) := by
      have qb : ({q,b} : Finset V) ⊆ tri q b c := by rw [← tri_ends];exact subset_insert _ _
      apply simplex_subset qb
      have inc : ({q,b} : Finset V) ⊆ tri q a b := by
        rw [tri_tail,← tri_ends];exact subset_insert _ _
      refine simplex_restrict hu inc ?_
      intro j hj no
      have ja : j=a := by simp only [tri,mem_insert,mem_singleton] at hj no;grind
      exact (simplex_point u).2.1 j (by rw [ja];exact fresh)
    have lower := old e contact path
    have advance := k.compare (y:=develop _ p y) sup nn atSpoke
    linarith only [advance,lower,cost]

theorem shortest (s : Fan p q F a b z d) {x y : Point F}
    (hx : x.val=dirac a) (hy : y.val=dirac z)
    (j : Joined (panel F) (develop F p) x y) : d ≤ pathDist F p x y := by
  obtain ⟨φ,_,l⟩ := s.calibrated
  refine j.lower ?_
  intro k c r
  have h : x.val ∈ simplex (tri q a b) := by rw [hx];exact dirac_mem (by simp [tri])
  have e := l hy h r.reverse
  rw [develop_dirac p hx,sub_self] at e
  simpa [dot] using e

end Fan
end Oct.Marked
