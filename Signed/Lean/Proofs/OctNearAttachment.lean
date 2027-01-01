import OctNearScales
import OctNearAngles

/-! Quantitative alignment and scale control without assuming
that the pair of ordinary terminal sites coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z z' : Plane}
    {d e : ℝ} {v w : V} {F G : V → V} {i j : ℕ}

theorem near_ordinary (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (za : Ordinary a z) (zb : Ordinary b z')
    (mx : (z,x) ∈ a.rods) (my : (z',y) ∈ b.rods)
    (near : 16*dist z z' < min a.scale b.scale) :
    |a.scale-b.scale| ≤ 4*dist z z' ∧
    ∃ v : V, N v = 1 ∧ x.pt-z.pt = (a.scale/2) • v ∧
      y.pt-z'.pt = (b.scale/2) • (-v) := by
  obtain ⟨F,f⟩ := ordinary_info za mx
  obtain ⟨G,g⟩ := ordinary_info zb my
  have r := near_frames h ha hb ne f g near
  have r' : ∀ v, F v = -G v := by intro v;rw [r,neg_neg]
  obtain ⟨edge,m⟩ := aligned_tips h ha hb ne f g r near
  obtain ⟨w,n⟩ := aligned_tips h hb ha ne.symm g f r' (by rw [dist_comm,min_comm];exact near)
  rw [dist_comm] at n
  refine ⟨abs_le.mpr ⟨by linarith only [n],by linarith only [m]⟩,F sw,?_,edge,?_⟩
  · rw [f.move.norm]
    simp [N,sw,abs_of_pos u_pos,q,u]
    nlinarith only [r_sq]
  rw [w,r]

end Oct.Recover

#print axioms Oct.Recover.near_ordinary
