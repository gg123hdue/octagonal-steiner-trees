import OctOppositeArmFrame
import OctOppositeArmScale
import OctOppositeArmData

/-! A straight-through meeting of two ordinary tips is a meeting
of two end tips in equal-scale blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z : Plane}
    {d e : ℝ} {v w : V} {F G : V → V}

theorem end_forced (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) (da : Data a z v d F) (db : Data b z w e G)
    (eq : G Model.c = -F Model.c) : d = a.scale/2 ∧ a.scale ≤ b.scale := by
  have k : b.Contact z (F (-Model.c)) := by
    rw [da.move.neg,← eq]
    exact db.side
  refine ⟨da.middle.resolve_right ?_,scale_le_of_side h ha hb ne da.site db.site da.move da.last k⟩
  intro l
  have bad := h.contact_separation ha hb ne da.site db.site l k
  rw [sub_self,N_zero] at bad
  linarith

theorem opposite_arm
    (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (za : Ordinary a z) (zb : Ordinary b z)
    (mx : (z,x) ∈ a.rods) (my : (z,y) ∈ b.rods)
    (nd : 0 < d) (ne' : 0 < e) (nv : N v = 1)
    (dx : x.pt-z.pt = d • v) (dy : y.pt-z.pt = e • (-v)) :
    d = e ∧ d = a.scale/2 ∧ e = b.scale/2 := by
  obtain ⟨F,f⟩ := tip_data za mx nd nv dx
  obtain ⟨G,g⟩ := tip_data zb my ne' (by rw [N_neg,nv]) dy
  have agree := side_neg f.move g.move (by rw [g.dir,f.dir])
    (h.contact_separation ha hb ne f.site g.site f.side g.side)
  obtain ⟨af,le⟩ := end_forced h ha hb ne f g agree
  obtain ⟨bg,ge⟩ := end_forced h hb ha ne.symm g f (by rw [agree,neg_neg])
  exact ⟨by rw [af,bg,le_antisymm le ge],af,bg⟩

end Oct.Recover

#print axioms Oct.Recover.opposite_arm
