import MarkedWinding

/-!
For a strict convex quadrilateral, move mass along its unique affine
dependence until one of the two weights opposite the diagonal vanishes.
This gives a continuous section from the whole four-vertex simplex onto
the triangulation, with the same developed coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset

variable {V : Type*} [DecidableEq V] {p : V → Plane} {i j u v : V}

def pairPatch (i j u v : V) : Complex V := {tri i j v,tri i j u}

theorem pair_vertices (i j u v : V) : vertices (pairPatch i j u v) = {i,j,u,v} := by
  ext x
  simp [vertices,pairPatch,tri]
  grind

structure ConvexPair (p : V → Plane) (i j u v : V) : Prop where
  first : 0 < turn (p i) (p j) (p u)
  second : 0 < turn (p j) (p i) (p v)
  left : 0 < turn (p i) (p v) (p u)
  right : 0 < turn (p v) (p j) (p u)

omit [DecidableEq V] in
theorem turn_ne (p : V → Plane) {x y z : V} (h : 0 < turn (p x) (p y) (p z)) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_,?_,?_⟩ <;> intro e <;> simp [e,turn,Lattice.det] at h
  exact (not_lt.mpr (mul_comm _ _).le) h

namespace ConvexPair

omit [DecidableEq V] in
theorem ne (q : ConvexPair p i j u v) : i≠j ∧ i≠u ∧ i≠v ∧ j≠u ∧ j≠v ∧ u≠v := by
  have a := turn_ne p q.first
  have b := turn_ne p q.second
  have c := turn_ne p q.left
  exact ⟨a.1,a.2.1,b.2.2,a.2.2,b.2.1,c.2.2.symm⟩

omit [DecidableEq V] in
theorem reverse (q : ConvexPair p i j u v) : ConvexPair p u v j i := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [turn_rotate,turn_rotate]; exact q.right
  · rw [turn_rotate]; exact q.left
  · rw [turn_rotate,turn_rotate]; exact q.first
  · rw [turn_rotate]; exact q.second

def signed (p : V → Plane) (i j u v k : V) : ℝ :=
  if k=i then turn (p v) (p j) (p u)
  else if k=j then turn (p i) (p v) (p u)
  else if k=u then -turn (p j) (p i) (p v)
  else if k=v then -turn (p i) (p j) (p u)
  else 0

theorem signs (q : ConvexPair p i j u v) :
    0 < signed p i j u v i ∧ 0 < signed p i j u v j ∧
    signed p i j u v u < 0 ∧ signed p i j u v v < 0 := by
  obtain ⟨ij,iu,iv,ju,jv,uv⟩ := q.ne
  simp [signed,ij.symm,iu.symm,iv.symm,ju.symm,jv.symm,uv.symm]
  exact ⟨q.right,q.left,q.second,q.first⟩

theorem total (q : ConvexPair p i j u v) :
    ∑ k ∈ vertices (pairPatch i j u v), signed p i j u v k = 0 := by
  obtain ⟨ij,iu,iv,ju,jv,uv⟩ := q.ne
  rw [pair_vertices]
  simp [sum_insert,ij,iu,iv,ju,jv,uv,signed,ij.symm,iu.symm,iv.symm,ju.symm,jv.symm,uv.symm,
    turn,Lattice.det]
  ring

theorem moment (q : ConvexPair p i j u v) :
    ∑ k ∈ vertices (pairPatch i j u v), signed p i j u v k • (p k).pt = 0 := by
  obtain ⟨ij,iu,iv,ju,jv,uv⟩ := q.ne
  rw [pair_vertices]
  simp [sum_insert,ij,iu,iv,ju,jv,uv,signed,ij.symm,iu.symm,iv.symm,ju.symm,jv.symm,uv.symm]
  apply Prod.ext <;> simp [turn,Lattice.det] <;> ring

def amount (p : V → Plane) (i j u v : V) (x : V → ℝ) :=
  min (x u / (- signed p i j u v u)) (x v / (- signed p i j u v v))

def project (p : V → Plane) (i j u v : V) (x : V → ℝ) (k : V) :=
  x k + amount p i j u v x * signed p i j u v k

theorem project_cont (p : V → Plane) (i j u v : V) :
    Continuous (project p i j u v) := by
  apply continuous_pi
  intro k
  exact (continuous_apply k).add
    ((((continuous_apply u).div_const _).min ((continuous_apply v).div_const _)).mul
      continuous_const)

theorem value (q : ConvexPair p i j u v) (x : V → ℝ) :
    evaluate p (vertices (pairPatch i j u v)) (project p i j u v x) =
    evaluate p (vertices (pairPatch i j u v)) x := by
  apply Plane.ext
  simp only [evaluate,project,add_smul,mul_smul,sum_add_distrib,← smul_sum,q.moment,smul_zero,
    add_zero]

end ConvexPair
end Oct.Marked
