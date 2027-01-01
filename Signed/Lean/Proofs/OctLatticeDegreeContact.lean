import OctLatticePaths
import OctLatticeSectorTips

/-! A scale-free test for contacts of blocks incident at a terminal. -/

set_option autoImplicit false

namespace Oct.Lattice.Assembly
noncomputable section
open Marked Finset Motion.PlaneLift Sector
open scoped Classical

variable {s : Finset Plane} {P : List Block} {A : Matrix} {z x y : Plane}
    {a b : Block} {v w : V}

private theorem joint_bound {l r : Finset Plane} {B : Matrix} {Q : List Block}
    (_d : Divide s l r z) (f : Layout l A P) (g : Layout r B Q) (t : Compatible l r z)
    (ha : a ∈ P) (hb : b ∈ Q) (hx : x ∈ a.sites) (hy : y ∈ b.sites)
    (za : z ∈ a.sites) (zb : z ∈ b.sites) (nx : x ≠ z) (ny : y ≠ z) :
    max a.scale b.scale ≤ dist x y := by
  have k := t _ (f.tree.cover.member ha hx) _ (g.tree.cover.member hb hy)
  rwa [f.local_level ha hx za nx,g.local_level hb zb hy (Ne.symm ny)] at k

theorem Layout.cross_scale (h : Layout s A P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) (za : z ∈ a.sites) (zb : z ∈ b.sites)
    (hx : x ∈ a.sites) (hy : y ∈ b.sites) (nx : x ≠ z) (ny : y ≠ z) :
    max a.scale b.scale ≤ dist x y := by
  induction h with
  | one c => exact (ne ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm)).elim
  | @join s l r p A B P Q d f g test i j =>
    have k := d.valid f.tracks g.tracks test
    have common (u : z ∈ l) (v : z ∈ r) : z = p :=
      mem_singleton.mp (show z ∈ ({p} : Finset Plane) by
        rw [← d.joint]; exact mem_inter.mpr ⟨u,v⟩)
    rcases List.mem_append.mp ha with u|u <;> rcases List.mem_append.mp hb with v|v
    · exact i u v
    · obtain rfl := common (f.tree.cover.member u za) (g.tree.cover.member v zb)
      exact joint_bound d f g k u v hx hy za zb nx ny
    · obtain rfl := common (f.tree.cover.member v zb) (g.tree.cover.member u za)
      exact joint_bound d.flip g f k.flip u v hx hy za zb nx ny
    exact j u v

theorem Incidence.cross_scale (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) (za : z ∈ a.sites) (zb : z ∈ b.sites)
    (hx : x ∈ a.sites) (hy : y ∈ b.sites) (nx : x ≠ z) (ny : y ≠ z) :
    max a.scale b.scale ≤ dist x y := by
  obtain ⟨_,_,p,g⟩ := h.decompose
  exact g.cross_scale (p.mem_iff.mp ha) (p.mem_iff.mp hb) ne za zb hx hy nx ny

def Block.Contact (a : Block) (z : Plane) (v : V) : Prop :=
  N v = 1 ∧ ∃ x ∈ a.sites, x.pt - z.pt = a.scale • v

private theorem shorten {α β : ℝ} (p : 0 < β) (k : β ≤ α) (n : N v = 1)
    (near : N (v-w) < 1) : N (α • v - β • w) < α := by
  rw [show α • v - β • w = (α-β) • v + β • (v-w) by
    rw [sub_smul,smul_sub]; abel]
  apply lt_of_le_of_lt (N_add_le _ _)
  rw [N_smul,N_smul,abs_of_pos p,abs_of_nonneg (sub_nonneg.mpr k),n]
  linarith only [mul_lt_mul_of_pos_left near p]

theorem Incidence.contact_separation (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) (za : z ∈ a.sites) (zb : z ∈ b.sites)
    (u : a.Contact z v) (t : b.Contact z w) : 1 ≤ N (v-w) := by
  obtain ⟨n,x,hx,e⟩ := u
  obtain ⟨m,y,hy,f⟩ := t
  have nz {p : Plane} {c : Block} {d : V} (l : N d = 1)
      (g : p.pt - z.pt = c.scale • d) : p ≠ z := by
    intro eq
    have k := congrArg N g
    rw [eq,sub_self,N_zero,N_smul,abs_of_pos c.pos,l,mul_one] at k
    exact c.pos.ne k
  have low := h.cross_scale ha hb ne za zb hx hy (nz n e) (nz m f)
  rw [Plane.dist_def,← sub_sub_sub_cancel_right x.pt y.pt z.pt,e,f] at low
  by_contra! bad
  rcases le_total a.scale b.scale with k|k
  · rw [N_sub_comm] at low bad
    exact (shorten a.pos k m bad).not_ge ((le_max_right _ _).trans low)
  exact (shorten b.pos k n bad).not_ge ((le_max_left _ _).trans low)

end
end Oct.Lattice.Assembly
