import OctFlipAxis

/-! A flip chosen at a collinear face persists on a whole
neighbourhood of weakly oriented drawings. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Marked
open Finset Filter Oct.Motion
open Oct.Extremal (dev)
open scoped Classical Topology

variable {V : Type} [DecidableEq V] {D B : Complex V} {p : V → XY}
  {i j u v : V} {t : ℝ}

def InsideProjection (r : XY) (p : V → Plane) (i j u v : V) :=
  readAt r (p u) ∈ Set.Ioo (readAt r (p i)) (readAt r (p j)) ∧
  readAt r (p v) ∈ Set.Ioo (readAt r (p i)) (readAt r (p j))

theorem Quad.axis (q : Quad D (dev p) i j u v t)
    (nz : NoZero D (dev p))
    (cover : ∀ a ∈ D, Flat (dev p) a →
      perimeter (dev p) a ≤ perimeter (dev p) (tri i j v)) :
    ∃ r, InsideProjection r (dev p) i j u v := by
  by_cases off : turn (dev p i) (dev p j) (dev p u) = 0
  · have flat : Flat (dev p) (tri i j u) := ⟨i,j,u,rfl,off⟩
    have small := cover _ q.first flat
    rw [per_line (q.disk.card _ q.second) rfl q.between q.on_side,
        per_tri (dev p) (q.disk.card _ q.first) rfl] at small
    obtain ⟨s,hs,eq⟩ := nz.between q.disk q.first rfl flat
      (by linarith [dist_nonneg (x:=dev p j) (y:=dev p u)])
      (by linarith [dist_nonneg (x:=dev p i) (y:=dev p u)])
    obtain ⟨r,h⟩ := readPair
      (nz _ q.first i (by simp [tri]) j (by simp [tri]) q.ne.1)
    exact ⟨r,by rw [InsideProjection,eq,q.on_side]; exact ⟨readInside h hs,readInside h q.between⟩⟩
  · obtain ⟨r,e⟩ := readOff off
    exact ⟨r,e,by rw [q.on_side]; exact readInside (e.1.trans e.2) q.between⟩

variable {r : XY}

omit [DecidableEq V] in
theorem InsideProjection.nearby (h : InsideProjection r (dev p) i j u v) :
    ∀ᶠ q in 𝓝 p, InsideProjection r (dev q) i j u v := by
  have c (x : V) : Continuous (fun z : V → XY => readAt r (dev z x)) := by
    simp only [readAt,dev,Lattice.det]
    fun_prop
  have lt (x y : V) (d : readAt r (dev p x) < readAt r (dev p y)) :
      ∀ᶠ q in 𝓝 p, readAt r (dev q x) < readAt r (dev q y) :=
    (c x).continuousAt.eventually_lt (c y).continuousAt d
  exact ((lt i u h.1.1).and (lt u j h.1.2)).and ((lt i v h.2.1).and (lt v j h.2.2))

omit [DecidableEq V] in
theorem InsideProjection.change {z : V → Plane} (h : InsideProjection r z i j u v)
    (a : 0 < turn (z i) (z j) (z u))
    (b : 0 < turn (z j) (z i) (z v)) : ConvexPair z i j u v := by
  have wide : 0 < readAt r (z j) - readAt r (z i) := sub_pos.mpr (h.1.1.trans h.1.2)
  refine ⟨a,b,?_,?_⟩
  · apply pos_of_mul_pos_right _ wide.le
    rw [show (readAt r (z j)-readAt r (z i)) * turn (z i) (z v) (z u) =
      (readAt r (z v)-readAt r (z i)) * turn (z i) (z j) (z u) +
      (readAt r (z u)-readAt r (z i)) * turn (z j) (z i) (z v) by
        simp [readAt,Lattice.det,turn];ring]
    exact add_pos (mul_pos (sub_pos.mpr h.2.1) a) (mul_pos (sub_pos.mpr h.1.1) b)
  · apply pos_of_mul_pos_right _ wide.le
    rw [show (readAt r (z j)-readAt r (z i)) * turn (z v) (z j) (z u) =
      (readAt r (z j)-readAt r (z v)) * turn (z i) (z j) (z u) +
      (readAt r (z j)-readAt r (z u)) * turn (z j) (z i) (z v) by
        simp [readAt,Lattice.det,turn];ring]
    exact add_pos (mul_pos (sub_pos.mpr h.2.2) a) (mul_pos (sub_pos.mpr h.1.2) b)

end Oct.Marked
