import OctRecoverRay
import OctLatticeCompass

/-! A line parallel to an allowed direction cannot approximate
a different compass ray far from the common origin. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z : Plane}
    {d e : ℝ} {v w : V} {F G : V → V}

variable {l k D : ℝ}

private theorem test_y {n : ℕ} (hn : n<8) (hl : 0 < l)
    (t : |(l • compass n-k • compass 0).2| < l/4) :
    compass n = compass 0 ∨ compass n = - compass 0 := by
  have u1 := mul_lt_mul_of_pos_left (show 1/2 < u by unfold u; linarith only [r_lo]) hl
  interval_cases n <;> first | (left;rfl) | (right;ext <;> norm_num [compass];done) |
    (rw [abs_lt] at t; simp [compass] at t; linarith only [t,hl,u1])

theorem compass_line (i : ∃ j<8, v = compass j) (j : ∃ j<8, w = compass j)
    (hl : 0 < l) (h : N (l • v - k • w) < l/4) : v = w ∨ v = -w := by
  obtain ⟨a,ha,rfl⟩ := i
  obtain ⟨b,hb,rfl⟩ := j
  have m := spin_move b
  have e : spin b (compass b) = compass 0 := by
    rw [spin_compass hb hb,show (b+8-b)%8=0 by omega]
  have near : N (l • compass ((a+8-b)%8) - k • compass 0) < l/4 := by
    rw [← spin_compass hb ha,← e,← m.scalar,← m.scalar,← m.sub,m.norm]
    exact h
  have side := test_y (by omega) hl ((snd_le_N _).trans_lt near)
  rw [← spin_compass hb ha,← e,← m.neg] at side
  obtain ⟨_,_,left,_⟩ := m.inverse
  exact side.imp (fun p => left.injective p) (fun p => left.injective p)

theorem compass_unit (j : ∃ j<8, w = compass j) : N w = 1 := by
  obtain ⟨b,hb,rfl⟩ := j
  rw [← N_spin b,spin_compass hb hb,show (b+8-b)%8=0 by omega]
  norm_num [N,compass]

theorem compass_test (i : ∃ j<8, v = compass j) (j : ∃ j<8, w = compass j)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (hd : 0 ≤ D)
    (near : dist (go x v l) (go y w k) ≤ D) (base : dist x y ≤ D)
    (far : 16*D<l) : v=w := by
  have hp : 0 < l := by linarith only [hd,far]
  have m : N (l • v - k • w) < l/4 := by
    have s := N_add_le ((go x v l).pt-(go y w k).pt) (y.pt-x.pt)
    rw [show (go x v l).pt-(go y w k).pt+(y.pt-x.pt) = l • v - k • w by
      unfold go; dsimp only; abel, N_sub_comm y.pt x.pt] at s
    rw [Plane.dist_def] at base near
    linarith only [hd,far,s,base,near]
  rcases compass_line i j hp m with p|p
  · exact p
  rw [p,smul_neg,show -(l • w) - k • w = -(l • w + k • w) by abel,
    ← add_smul,N_neg,N_smul,abs_of_nonneg (add_nonneg hl hk),compass_unit j] at m
  linarith

end Oct.Recover

#print axioms Oct.Recover.compass_line
#print axioms Oct.Recover.compass_test
