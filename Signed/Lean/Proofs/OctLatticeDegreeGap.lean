import OctLatticeDegreeContact
import OctLatticeSupport

/-! Exact contact comparisons for arm gaps of zero, one and two octants. -/

set_option autoImplicit false
namespace Oct.Lattice.Assembly
noncomputable section
open Marked Finset Motion.PlaneLift Sector
open scoped Classical

namespace Degree
open Sector

def Left (v : V) := v = mirrorX Sector.B ∨ v = C
def Right (v : V) := v = Sector.B ∨ v = mirrorX C

private theorem tiny : (1+q^2)/4 < 1 := near_le.trans_lt strict

private theorem same {x y : V} (hx : Right x) (hy : Right y) : N (x-y) < 1 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · simp
  · exact near_right.trans_lt tiny
  · rw [N_sub_comm]; exact near_right.trans_lt tiny
  simp

theorem spin_B : cw (mirrorX Sector.B) = Sector.B := by
  ext <;> simp [cw,mirrorX,Sector.B,Model.b,u] <;> nlinarith only [r_sq]

private theorem next {x y : V} (hx : Right x) (hy : Left y) : N (x-spin 1 y) < 1 := by
  change N (x-cw y) < 1
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · simp [spin_B]
  · rw [← spin_B,← cw_sub,N_cw,near]; exact tiny
  · rw [spin_B,N_sub_comm,near_right]; exact tiny
  have k : N (mirrorX C - cw C) ≤ N (mirrorX C - Sector.B) + N (Sector.B - cw C) := by
    simpa only [sub_add_sub_cancel] using N_add_le (mirrorX C - Sector.B) (Sector.B - cw C)
  rw [N_sub_comm (mirrorX C) Sector.B,near_right,← spin_B,← cw_sub,N_cw,near] at k
  apply k.trans_lt
  unfold q
  nlinarith only [r_lo,r_sq]

private theorem second {x y : V} (hx : Right x) (hy : Left y) : N (x-spin 2 y) < 1 := by
  rw [spin_two,N_as_max,max_lt_iff]
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp only [Sector.B,C,Model.b,Model.c,mirrorX,Prod.fst_sub,Prod.snd_sub,q] <;>
    rw [abs_of_neg (by linarith only [r_lo,r_hi]),abs_of_pos (by linarith only [r_lo,r_hi])] <;>
    constructor <;> nlinarith only [r_lo,r_hi,r_sq]

/-- An arm at clockwise index i has a contact on either side of its ray. -/
structure Fan (a : Block) (z : Plane) (i : ℕ) : Prop where
  bound : i < 8
  left : ∃ v, Left v ∧ a.Contact z (spin i v)
  right : ∃ v, Right v ∧ a.Contact z (spin i v)

variable {s : Finset Plane} {P : List Block} {z : Plane} {a b : Block} {i j : ℕ}

private theorem close_index (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) (za : z ∈ a.sites) (zb : z ∈ b.sites)
    (f : Fan a z i) (g : Fan b z j) {d : ℕ} (hd : d ≤ 2) (eq : j = (i+d)%8) : False := by
  obtain ⟨x,hx,u⟩ := f.right
  have test {y : V} (t : b.Contact z (spin j y)) (k : N (x-spin d y) < 1) : False := by
    have r := h.contact_separation ha hb ne za zb u t
    rw [eq,spin_mod8,spin_sum,← spin_sub,N_spin] at r
    exact k.not_ge r
  interval_cases d
  · obtain ⟨y,hy,t⟩ := g.right
    exact test t (same hx hy)
  · obtain ⟨y,hy,t⟩ := g.left
    exact test t (next hx hy)
  obtain ⟨y,hy,t⟩ := g.left
  exact test t (second hx hy)

/-- The discrete smaller angle is at least three octants, i.e. 135 degrees. -/
theorem gap (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) (za : z ∈ a.sites) (zb : z ∈ b.sites)
    (f : Fan a z i) (g : Fan b z j) : (i+3 ≤ j ∧ j ≤ i+5) ∨ (j+3 ≤ i ∧ i ≤ j+5) := by
  have l := f.bound
  have r := g.bound
  have p : 2 < (j+8-i)%8 := lt_of_not_ge fun hk => close_index h ha hb ne za zb f g hk (by omega)
  have q : 2 < (i+8-j)%8 := lt_of_not_ge fun hk => close_index h hb ha ne.symm zb za g f hk (by omega)
  omega

end Degree
end
end Oct.Lattice.Assembly
