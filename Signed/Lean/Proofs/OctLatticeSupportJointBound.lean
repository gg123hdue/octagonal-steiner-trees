import OctLatticeSupportJointSeed

/-! Separation of the additional contact fixes the transverse signs at a three-octant joint. -/

set_option autoImplicit false
namespace Oct.Lattice.Assembly
noncomputable section
open Marked Finset Motion.PlaneLift Sector Degree
open scoped Classical

namespace Joint

def Inside (f : V) : Prop := ∀ x, dot f x ≤ u * N x

theorem Inside.strictly {f : V} (h : Inside f) {x : V} (ne : x ≠ 0) : dot f x < N x :=
  (h x).trans_lt (mul_lt_of_lt_one_left ((N_pos_iff x).mpr ne) strict)

theorem Inside.rotate {f : V} (h : Inside f) (k : ℕ) : Inside (spin k f) := by
  intro x
  obtain ⟨_,_,_,onto⟩ := (spin_move k).inverse
  rw [← onto x,spin_dot,N_spin]
  exact h _

private theorem box {f : V} (hx : |f.1| ≤ u) (hy : |f.2| ≤ 1-u) : Inside f := by
  have prod : q*u = 1-u := by unfold q u; nlinarith only [r_sq]
  have pol : Polar (f.1/u,f.2/u) := polar_x
    (by rw [abs_div,abs_of_pos u_pos];exact (div_le_one u_pos).mpr hx)
    (by rw [abs_div,abs_of_pos u_pos,div_le_iff₀ u_pos,prod];exact hy)
  intro x
  have b := mul_le_mul_of_nonneg_left (pol x) u_pos.le
  simp only [dot] at b ⊢
  rwa [mul_add,← mul_assoc,← mul_assoc,u_pos.ne' |> mul_div_cancel₀ f.1,
    u_pos.ne' |> mul_div_cancel₀ f.2] at b

def far : V := spin 3 C

private theorem third (x : V) : spin 3 x = (u*(x.2-x.1),-u*(x.1+x.2)) := by
  rw [show 3 = 1+2 by rfl,spin_sum,spin_two]
  change cw _ = _
  ext <;> simp [cw,spin] <;> ring

private theorem reverse : spin 3 (mirrorX far) = mirrorX C := by
  rw [far,third,third]
  ext <;> simp [mirrorX,u] <;> nlinarith only [congrArg (fun k : ℝ => k*C.1) r_sq,
    congrArg (fun k : ℝ => k*C.2) r_sq]

private theorem extra {y : V} (l : Degree.Left y) : N (far-spin 3 y) < 1 := by
  rw [far,← spin_sub,N_spin]
  rcases l with rfl|rfl
  · rw [N_sub_comm,near]; exact near_le.trans_lt strict
  simp

private theorem extra' {x : V} (r : Right x) : N (x-spin 3 (mirrorX far)) < 1 := by
  rw [reverse]
  rcases r with rfl|rfl
  · rw [near_right]; exact near_le.trans_lt strict
  simp

structure Frame (a : Block) (z : Plane) (f : V) (i : ℕ) (t : ℝ) : Prop where
  fan : Fan a z i
  value : f = spin i (head t)
  limits : u-1 ≤ t ∧ t ≤ 1-u
  negative : t < 0 → a.Contact z (spin i far)
  positive : 0 < t → a.Contact z (spin i (mirrorX far))

variable {s : Finset Plane} {P : List Block} {z : Plane} {a b : Block}
    {i j : ℕ} {t w : ℝ} {f g : V}

private theorem signs (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) (za : z ∈ a.sites) (zb : z ∈ b.sites)
    (m : Frame a z f i t) (n : Frame b z g j w) (eq : j = (i+3)%8) : 0 ≤ t ∧ w ≤ 0 := by
  have sep {x y : V} (p : a.Contact z (spin i x)) (d : b.Contact z (spin j y)) :
      1 ≤ N (x-spin 3 y) := by
    have k := h.contact_separation ha hb ne za zb p d
    rwa [eq,spin_mod8,spin_sum,← spin_sub,N_spin] at k
  constructor
  · by_contra! k
    obtain ⟨_,l,q⟩ := n.fan.left
    exact (extra l).not_ge (sep (m.negative k) q)
  by_contra! k
  obtain ⟨_,r,p⟩ := m.fan.right
  exact (extra' r).not_ge (sep p (n.positive k))

private theorem forward (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) (za : z ∈ a.sites) (zb : z ∈ b.sites)
    (m : Frame a z f i t) (n : Frame b z g j w) {d : ℕ} (eq : j = (i+d)%8)
    (hd : d = 3 ∨ d = 4) : Inside (f+g) := by
  have reduce (k : Inside (head t + spin d (head w))) : Inside (f+g) := by
    rw [m.value,n.value,eq,spin_mod8,spin_sum,← (spin_move i).add_eq]
    exact k.rotate i
  apply reduce
  obtain ⟨a₁,a₂⟩ := m.limits
  obtain ⟨b₁,b₂⟩ := n.limits
  rcases hd with rfl|rfl
  · obtain ⟨pt,pw⟩ := signs h ha hb ne za zb m n eq
    rw [third]
    apply box <;> simp only [head,Prod.fst_add,Prod.snd_add,abs_le,u] <;>
      unfold u at a₁ a₂ b₁ b₂ <;> constructor <;>
      nlinarith only [r_lo,r_hi,r_sq,a₁,a₂,b₁,b₂,pt,pw,mul_nonneg r_nn pt,
        mul_nonneg r_nn (neg_nonneg.mpr pw),mul_le_mul_of_nonneg_left b₁ r_nn]
  rw [spin_four]
  apply box <;> simp only [head,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,abs_le] <;>
    constructor <;> linarith only [a₁,a₂,b₁,b₂,strict,show 2/3 < u by unfold u;linarith [r_lo]]

theorem sum_bound (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) (za : z ∈ a.sites) (zb : z ∈ b.sites)
    (m : Frame a z f i t) (n : Frame b z g j w) : Inside (f+g) := by
  have p := gap h ha hb ne za zb m.fan n.fan
  have hi := m.fan.bound
  have hj := n.fan.bound
  by_cases k : (j+8-i)%8 ≤ 4
  · exact forward h ha hb ne za zb m n (d:=(j+8-i)%8) (by omega) (by omega)
  rw [add_comm]
  exact forward h hb ha ne.symm zb za n m (d:=(i+8-j)%8) (by omega) (by omega)

end Joint
end
end Oct.Lattice.Assembly
