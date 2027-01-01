import OctDirectMotion
import OctDirectSync

/-! Cost bookkeeping for moving both ends of a junction edge. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Arbor.Skeleton
open Oct.Lattice Oct.Direct Oct.Select Finset
open scoped Classical
variable {M J : Type} (t : Skeleton M J)
local notation "V" => (ℝ × ℝ)

variable {ι : Type} [Fintype ι]

def spend (H : V → ℝ) (z : ι → V) := ∑ i, H (z i)

theorem spend_add (H : V → ℝ) (z : ι → V) (i : ι) (v : V) :
    spend H (z + atEdge i v) = spend H z + (H (z i + v)-H (z i)) := by
  have h : spend H (z + atEdge i v) - spend H z = H (z i + v) - H (z i) := by
    rw [spend,spend,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp [atEdge]
    · intro j _ ne
      simp [atEdge,ne]
    · simp
  linarith only [h]

theorem distinct_children {j k : J} {a b : Bool} (h : t.child j a = t.child k b) :
    j=k ∧ a=b := by
  simpa using t.out.injective h

theorem ne_child (j : J) (b : Bool) : Sum.inr j ≠ t.child j b :=
  fun e => (t.step j b).ne (congrArg t.depth e)

theorem flat_nudge {j k : J} {b : Bool} (e : t.child j b = Sum.inr k) (a : V) :
    t.nudge j a + t.nudge k a =
      atEdge (.inr j) a + atEdge (t.child j (!b)) (-a) +
        atEdge (t.child k false) (-a) + atEdge (t.child k true) (-a) := by
  simp only [nudge,map_neg,← e]
  cases b <;> simp only [Bool.not_true,Bool.not_false] <;>abel

variable [Fintype M] [Fintype J]

theorem spend_pair {j k : J} {b : Bool} (e : t.child j b = Sum.inr k)
    (z : M ⊕ J → V) (a : V) (H : V → ℝ) (neg : ∀ v, H (-v) = H v) :
    spend H (z+(t.nudge j a+t.nudge k a)) =
      spend H z + Delta H (-z (.inr j)) (z (t.child j (!b)))
        (z (t.child k false)) (z (t.child k true)) a := by
  have lt := (t.step j b).trans_eq (congrArg t.depth e)
  have djk : k ≠ j := by rintro rfl;exact Nat.lt_irrefl _ lt
  have c1 : t.child j (!b) ≠ .inr j := (t.ne_child _ _).symm
  have c2 (a : Bool) : t.child k a ≠ .inr j :=
    fun bad => (lt.trans (t.step k a)).ne (congrArg t.depth bad.symm)
  have c3 (a : Bool) : t.child k a ≠ t.child j (!b) :=
    fun bad => djk (t.distinct_children bad).1
  have c4 : t.child k true ≠ t.child k false :=
    fun bad => Bool.noConfusion (t.distinct_children bad).2
  have pos : H (-z (.inr j)-a) = H (z (.inr j)+a) := by
    rw [← neg (z (.inr j)+a),neg_add]
    congr 1
  rw [t.flat_nudge e]
  simp only [← add_assoc,spend_add,Pi.add_apply]
  simp only [atEdge,LinearMap.coe_mk,AddHom.coe_mk,c1,c2,c3,c4,ite_false,add_zero]
  rw [Delta,pos,neg]
  simp only [sub_eq_add_neg]
  ring

/-- The secondary comparison is on the same topology, with no change
of edge count or leaf labels. -/
def LeastChords (z : M ⊕ J → V) :=
  ∀ m, mass (z+t.motions m) = mass z →
    spend Eucl z ≤ spend Eucl (z+t.motions m)

theorem compare_pair {j k : J} {b : Bool} (e : t.child j b = Sum.inr k)
    {z : M ⊕ J → V} (secondary : t.LeastChords z) (a : V) :
    Delta N (-z (.inr j)) (z (t.child j (!b)))
      (z (t.child k false)) (z (t.child k true)) a = 0 →
    0 ≤ Delta Eucl (-z (.inr j)) (z (t.child j (!b)))
      (z (t.child k false)) (z (t.child k true)) a := by
  intro dz
  have evenN (v : V) : N (-v) = N v := by simp
  have evenE (v : V) : Eucl (-v) = Eucl v := by simp [Eucl,dot]
  have eq := t.spend_pair e z a N evenN
  rw [dz,add_zero] at eq
  have v := (LinearMap.range t.motions).add_mem (t.nudge_in j a) (t.nudge_in k a)
  obtain ⟨m,hm⟩ := v
  have low := secondary m (by rw [hm]; exact eq)
  rw [hm,t.spend_pair e z a Eucl evenE] at low
  linarith only [low]

end Oct.Arbor.Skeleton
