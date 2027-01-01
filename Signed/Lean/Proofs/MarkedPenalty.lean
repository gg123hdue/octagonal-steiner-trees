import MarkedLongest
import MarkedWinding

/-!
Strict descent for a maximal flat face. We count the perimeter twice,
which avoids division and makes the change in the two-flat case exactly
four times the change of diagonal length.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane}
  {i j u v : V} {t : ℝ}

def penalty (p : V → Plane) (a : Finset V) : ℝ :=
  if Flat p a then perimeter p a else 0

def defects (p : V → Plane) (D : Complex V) : ℝ := ∑ a ∈ D, penalty p a

theorem penalty_le (p : V → Plane) (a : Finset V) : penalty p a ≤ perimeter p a := by
  unfold penalty
  split
  · exact le_rfl
  · exact sum_nonneg (fun _ _ => sum_nonneg fun _ _ => dist_nonneg)

namespace Quad

theorem new_first (_q : Quad D p i j u v t) : tri i v u ∈ revised D i j u v :=
  mem_union_right _ (mem_insert_self _ _)

theorem new_second (_q : Quad D p i j u v t) : tri v j u ∈ revised D i j u v :=
  mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))

theorem shift (q : Quad D p i j u v t) :
    perimeter p (tri i v u) + perimeter p (tri v j u) =
      perimeter p (tri i j u) + perimeter p (tri i j v) +
        4 * (dist (p v) (p u) - dist (p i) (p j)) := by
  rw [per_tri p (q.same.disk.card _ q.new_first) rfl,
      per_tri p (q.same.disk.card _ q.new_second) rfl,
      per_tri p (q.disk.card _ q.first) rfl,per_tri p (q.disk.card _ q.second) rfl,
      dist_comm (p v) (p j)]
  ring

theorem local_descent (q : Quad D p i j u v t) (nz : NoZero D p)
    (bound : Flat p (tri i j u) → perimeter p (tri i j u) ≤ perimeter p (tri i j v)) :
    penalty p (tri i v u) + penalty p (tri v j u) <
      penalty p (tri i j u) + penalty p (tri i j v) := by
  have flat : Flat p (tri i j v) := ⟨i,j,v,rfl,by rw [q.on_side,turn_flat]⟩
  by_cases firstFlat : Flat p (tri i j u)
  · apply lt_of_le_of_lt (add_le_add (penalty_le _ _) (penalty_le _ _))
    rw [q.shift,penalty,penalty,ite_eq_left firstFlat,ite_eq_left flat]
    linarith [q.shrinks nz firstFlat (bound firstFlat)]
  · have nonzero := (flat_iff (i:=i) (j:=j) (k:=u) p (q.disk.card _ q.first) rfl).not.mp firstFlat
    have nf : ¬ Flat p (tri i v u) := by
      rw [flat_iff (i:=i) (j:=v) (k:=u) p (q.same.disk.card _ q.new_first) rfl,
        q.on_side,turn_mid]
      exact mul_ne_zero q.between.1.ne' nonzero
    have ns : ¬ Flat p (tri v j u) := by
      rw [flat_iff (i:=v) (j:=j) (k:=u) p (q.same.disk.card _ q.new_second) rfl,
        q.on_side,turn_end]
      exact mul_ne_zero (sub_pos.mpr q.between.2).ne' nonzero
    have pos : 0 < dist (p i) (p j) :=
      dist_pos.mpr (nz _ q.first i (by simp [tri]) j (by simp [tri]) q.ne.1)
    simp only [penalty,ite_eq_right nf,ite_eq_right ns,ite_eq_right firstFlat,
      ite_eq_left flat,per_line (q.disk.card _ q.second) rfl q.between q.on_side]
    linarith

theorem descent (q : Quad D p i j u v t) (nz : NoZero D p)
    (bound : Flat p (tri i j u) → perimeter p (tri i j u) ≤ perimeter p (tri i j v)) :
    defects p (revised D i j u v) < defects p D := by
  let r := rest D i j u v
  have hold : D = insert (tri i j u) (insert (tri i j v) r) := by
    have a := q.first
    have b := q.second
    ext s
    simp only [r,rest,mem_insert,mem_singleton,mem_sdiff]
    grind
  have new : revised D i j u v = insert (tri i v u) (insert (tri v j u) r) := by
    ext s
    simp only [r,revised,mem_union,mem_insert,mem_singleton]
    grind
  have ha : tri i j u ∉ insert (tri i j v) r := by
    simp [r,rest,q.different]
  have hb : tri i j v ∉ r := by simp [r,rest]
  have hc : tri i v u ∉ insert (tri v j u) r := by
    simp [r,q.disjoint.1,q.disjoint.2.2]
  have hd : tri v j u ∉ r := q.disjoint.2.1
  calc
    _ = penalty p (tri i v u) + (penalty p (tri v j u) + defects p r) := by
        rw [defects,new,sum_insert hc,sum_insert hd]; rfl
    _ < penalty p (tri i j u) + (penalty p (tri i j v) + defects p r) := by
        linarith [q.local_descent nz bound]
    _ = defects p D := by
        conv_rhs => rw [defects,hold,sum_insert ha,sum_insert hb]
        rfl

end Quad
end Oct.Marked
