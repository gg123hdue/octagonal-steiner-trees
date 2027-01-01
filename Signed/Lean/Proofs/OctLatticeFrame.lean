import OctLatticeSpokes
import BridgeLattice

/-!
Identification with the actual Disk.point evaluator, including the factor 40.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

/-- The p parameter underlying the certificate's s. -/
def phase (s : ℝ) := q*s/4

def pt (v : ℝ × ℝ) : Bridge.Pt ℝ := ⟨v.1,v.2⟩

@[simp] theorem pt_val (v : ℝ × ℝ) : (pt v).val = v := rfl

theorem axisA_eq (s : ℝ) :
    Bridge.axisA r s = pt ((40:ℝ) • A (phase s)) := by
  apply Bridge.Pt.eq
  · change 40+(-30+20*r)*s = 40*(1-q*(q*s/4))
    linear_combination (10*s)*q_sq + (20*s)*(show 1+q=r from one_add_q).symm
  · change (-10+10*r)*s = 40*(q*s/4)
    unfold q
    ring

theorem axisB_eq (s : ℝ) :
    Bridge.axisB r s = pt ((40:ℝ) • B (phase s)) := by
  apply Bridge.Pt.eq
  · change 20+(-20+10*r)*s = 40*(1/2-r*(q*s/4))
    unfold q
    linear_combination (10*s)*r_sq
  · change 60-20*r+(-40+30*r)*s = 40*(1-q/2+(1-q)*(q*s/4))
    unfold q
    linear_combination (10*s)*r_sq

theorem bridge_spin (k : ℕ) (x : ℝ × ℝ) :
    Bridge.spin r k (pt x) (pt (spin k x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine ⟨_,ih,?_⟩
    change 2*(cw (spin k x)).1 = r*((spin k x).1+(spin k x).2) ∧
      2*(cw (spin k x)).2 = r*((spin k x).2-(spin k x).1)
    simp only [cw,u]
    constructor <;> ring

/-- Concrete instance of the frame interface for every Lean run. -/
def frame (s : ℝ) (k : ℕ) : Bridge.Frame r s k where
  A := pt ((40:ℝ) • spin (k%4) (A (phase s)))
  B := pt ((40:ℝ) • spin (k%4) (B (phase s)))
  firstRay := by
    rw [axisA_eq, ← spin_smul]
    exact bridge_spin _ _
  nextRay := by
    rw [axisB_eq, ← spin_smul]
    exact bridge_spin _ _

theorem frame_point (s : ℝ) (k : ℕ) (v : Disk.Idx) :
    (Bridge.ev r s (Disk.point k v)).val =
    (40:ℝ) • spin (k%4) (indexPoint (A (phase s)) (B (phase s)) v.a v.b) := by
  rw [(frame s k).eval_point (by rw [← sq, r_sq])]
  rw [indexPoint,spin_add,spin_smul,spin_smul]
  change (v.a:ℝ) • ((40:ℝ) • spin (k%4) (A (phase s))) +
      (v.b:ℝ) • ((40:ℝ) • spin (k%4) (B (phase s))) = _
  rw [smul_add, smul_comm (v.a:ℝ), smul_comm (v.b:ℝ)]

end
end Oct.Lattice
