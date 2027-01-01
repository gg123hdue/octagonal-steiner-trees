import MotionStraight
import OctJunction

/-!
Scaling and interpolating short terminal portions in a metric chart.
The centre may lie on an open boundary edge. The only chart property
used here is equality of developed and intrinsic distances nearby.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Smooth Filter
open scoped Topology
variable {X I : Type} [TopologicalSpace X] {n : ℕ} {S : Surface X I n}
  {m x y z w : X} {r t : ℝ}

def armVec (S : Surface X I n) (m x : X) := S.p x - S.p m

def LocalFlat (S : Surface X I n) (m : X) (r : ℝ) : Prop :=
  0 < r ∧ ∀ x y, S.d m x < r → S.d m y < r → S.Straight x y

structure Tip (S : Surface X I n) (m x : X) (t r : ℝ) (u : X) : Prop where
  near : S.d m u < r/3
  along : armVec S m u = t • armVec S m x
  cost : S.d m x = t * G n (armVec S m x) + S.d u x

theorem scaled_tip (S : Surface X I n) (pos : 0 < S.d m x) (a : S.Straight m x)
    (ht : 0 < t) (lt : t < 1) (small : t*S.d m x < r/3) : ∃ u, Tip S m x t r u := by
  obtain ⟨u,h,k⟩ := S.split m x t ht lt
  refine ⟨u,h.trans_lt small,S.subpoint a pos ht lt h k,?_⟩
  have e : G n (armVec S m x) = S.d m x := (S.rev a).trans (S.sym _ _)
  rw [e,k]
  ring

theorem LocalFlat.short (h : LocalFlat S m r) (k : S.d m x < r) :
    S.Straight m x := h.2 _ _ (by rw [S.diag];exact h.1) k

theorem LocalFlat.reduce (h : LocalFlat S m r) {u : X} (a : Tip S m x t r u)
    (ht : 0 < t) (hw : S.d m w < r) {v : XY} (eq : armVec S m w = t • v) :
    S.d w x ≤ S.d m x + t * (G n (armVec S m x-v) - G n (armVec S m x)) := by
  have near := a.near
  have face := h.2 u w (by linarith [h.1]) hw
  have disp : S.p u-S.p w = t • (armVec S m x-v) := by
    rw [smul_sub,← a.along,← eq]
    unfold armVec
    rw [sub_sub_sub_cancel_right]
  unfold Surface.Straight at face
  rw [disp,G_smul,abs_of_pos ht] at face
  have k := S.tri w u x
  rw [S.sym w u] at k
  linarith only [a.cost,face,k]

theorem LocalFlat.return_cost (h : LocalFlat S m r) (ht : 0 < t)
    (hw : S.d m w < r) {v : XY} (eq : armVec S m w = t • v) :
    S.d m w = t * G n v := by
  have k : G n (armVec S m w) = S.d m w := (S.rev (h.short hw)).trans (S.sym _ _)
  rw [← k,eq,G_smul,abs_of_pos ht]

theorem LocalFlat.along (h : LocalFlat S m r) (hz : S.d m z < r)
    (ht : 0 < t) (lt : t < 1) : ∃ w, S.d m w < r ∧ armVec S m w = t • armVec S m z := by
  by_cases e : m=z
  · subst z
    exact ⟨m,hz,by simp [armVec]⟩
  obtain ⟨w,u,v⟩ := S.split m z t ht lt
  exact ⟨w,u.trans_lt ((mul_le_of_le_one_left (S.nonneg _ _) lt.le).trans_lt hz),
    S.subpoint (h.short hz) (S.pos e) ht lt u v⟩

end Oct.Marked
