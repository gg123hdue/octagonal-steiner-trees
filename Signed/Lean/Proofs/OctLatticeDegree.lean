import OctLatticeDegreeArms

/-!
A terminal of an admissible assembly belongs to at most two blocks.
The possible gaps of their actual inward rods are 135 or 180 degrees.
-/

set_option autoImplicit false
namespace Oct.Lattice.Assembly
noncomputable section
open Marked Finset Motion.PlaneLift Degree
open scoped Classical

namespace Incidence

variable {s : Finset Plane} {P : List Block} {z : Plane} {a b c : Block}

/-- Both rays refer to actual oriented rods. Their octant indices differ by
three, four or five, so that the smaller angle is at least 135 degrees. -/
theorem arm_gap (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) (za : z ∈ a.sites) (zb : z ∈ b.sites) :
    ∃ i j : ℕ, i < 8 ∧ j < 8 ∧ a.Arm z i ∧ b.Arm z j ∧
      ((i+3 ≤ j ∧ j ≤ i+5) ∨ (j+3 ≤ i ∧ i ≤ j+5)) := by
  obtain ⟨i,f,u⟩ := arms_at a za
  obtain ⟨j,g,v⟩ := arms_at b zb
  exact ⟨i,j,f.bound,g.bound,u,v,gap h ha hb ne za zb f g⟩

theorem no_three (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (za : z ∈ a.sites) (zb : z ∈ b.sites) (zc : z ∈ c.sites) :
    a = b ∨ a = c ∨ b = c := by
  by_contra! d
  obtain ⟨i,f,_⟩ := arms_at a za
  obtain ⟨j,g,_⟩ := arms_at b zb
  obtain ⟨k,m,_⟩ := arms_at c zc
  have ab := gap h ha hb d.1 za zb f g
  have ac := gap h ha hc d.2.1 za zc f m
  have bc := gap h hb hc d.2.2 zb zc g m
  omega

theorem degree (h : Incidence s P) (z : Plane) :
    (P.filter (fun b => decide (z ∈ b.sites))).length ≤ 2 := by
  let Q := P.filter (fun b => decide (z ∈ b.sites))
  have nd : Q.Nodup := h.nodup.filter _
  have mem (a : Block) (m : a ∈ Q) : a ∈ P ∧ z ∈ a.sites := by
    simpa only [Q,List.mem_filter,decide_eq_true_eq] using m
  change Q.length ≤ 2
  clear_value Q
  cases Q with
  | nil => simp
  | cons a Q =>
    cases Q with
    | nil => simp
    | cons b Q =>
      cases Q with
      | nil => simp
      | cons c Q =>
        obtain ⟨ha,za⟩ := mem a (by simp)
        obtain ⟨hb,zb⟩ := mem b (by simp)
        obtain ⟨hc,zc⟩ := mem c (by simp)
        simp only [List.nodup_cons,List.mem_cons,not_or] at nd
        exact (h.no_three ha hb hc za zb zc).elim
          (fun e => (nd.1.1 e).elim)
          (fun k => k.elim (fun e => (nd.1.2.1 e).elim) (fun e => (nd.2.1.1 e).elim))

end Incidence
end
end Oct.Lattice.Assembly

#print axioms Oct.Lattice.Assembly.Incidence.contact_separation
#print axioms Oct.Lattice.Assembly.Incidence.arm_gap
#print axioms Oct.Lattice.Assembly.Incidence.degree
