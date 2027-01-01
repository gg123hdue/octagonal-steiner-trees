import OctLatticeSupportJointBound

/-! The transverse sign and the extra contact on every oblique model tip. -/

set_option autoImplicit false
namespace Oct.Lattice.Assembly
noncomputable section
open Marked Finset Motion.PlaneLift Sector Degree Model
open scoped Classical

namespace Joint
variable {a : Block} {z : Plane} {f v w : V}

private theorem align {F : V → V} (m : Move F) {t : ℝ} (val : f = F (head t))
    (l : Degree.Left v) (r : Right w) (p : a.Contact z (F v)) (d : a.Contact z (F w))
    (lim : u-1 ≤ t ∧ t ≤ 0) (extra : t < 0 → a.Contact z (F far)) :
    ∃ i t, Frame a z f i t := by
  obtain ⟨k,e,_,h⟩ := m.frame
  rw [h] at p d val extra
  cases e
  · refine ⟨k%8,t,⟨by omega,⟨v,l,by rw [spin_mod8];exact p⟩,
      ⟨w,r,by rw [spin_mod8];exact d⟩⟩,by rw [spin_mod8];exact val,
      ⟨lim.1,by linarith [strict,lim.2]⟩,fun n => ?_,fun n => (n.not_ge lim.2).elim⟩
    rw [spin_mod8]
    exact extra n
  have refl (x : V) : reflect true x = spin 6 (mirrorX x) := by
    rw [show 6 = 2+4 by rfl,spin_sum,spin_four,spin_two]
    simp [reflect,mirror,mirrorX]
  rw [refl,← spin_sum] at p d val extra
  have l' : Right (mirrorX v) := by rcases l with rfl|rfl <;> simp [Right]
  have r' : Degree.Left (mirrorX w) := by rcases r with rfl|rfl <;> simp [Degree.Left]
  rw [show mirrorX (head t) = head (-t) by simp [mirrorX,head]] at val
  refine ⟨(k+6)%8,-t,⟨by omega,⟨_,r',by rw [spin_mod8];exact d⟩,
    ⟨_,l',by rw [spin_mod8];exact p⟩⟩,by rw [spin_mod8];exact val,
    ⟨by linarith [strict,lim.2],by linarith [lim.1]⟩,fun n => False.elim (by linarith [lim.2]),
    fun n => ?_⟩
  rw [spin_mod8]
  exact extra (by linarith)

private theorem contact (a : Block) (x y : Plane) (hy : y ∈ Model.six)
    (len : N v = 1) (e : y.pt-x.pt = v) : a.Contact (a.place x) (a.orient v) := by
  exact ⟨(a.symmetry.norm _).trans len,a.place y,mem_image.mpr ⟨_,check_terminals ▸ hy,rfl⟩,
    by simp only [Block.place,add_sub_add_left_eq_sub,← smul_sub,← a.symmetry.sub,e]⟩

private theorem axial (a : Block) (x p q : Plane) (k : ℕ) (hp : p ∈ Model.six)
    (hq : q ∈ Model.six) (l : p.pt-x.pt = spin k C) (r : q.pt-x.pt = spin k Sector.B) :
    ∃ i t, Frame a (a.place x) (a.orient (spin k vertical)) i t := by
  exact align (a.symmetry.comp (spin_move k)) (t:=0) (v:=C) (w:=Sector.B)
    (by simp [vertical,head]) (.inr rfl) (.inl rfl)
    (contact a x p hp (by rw [N_spin,c_norm]) l)
    (contact a x q hq (by rw [N_spin,b_norm]) r)
    ⟨by linarith [strict],le_rfl⟩ (fun n => (lt_irrefl _ n).elim)

private theorem oblique (a : Block) (x p q e : Plane) (k : ℕ) (hp : p ∈ Model.six)
    (hq : q ∈ Model.six) (he : e ∈ Model.six)
    (l : p.pt-x.pt = spin k (mirrorX Sector.B)) (r : q.pt-x.pt = spin k (mirrorX C))
    (d : e.pt-x.pt = spin k far) :
    ∃ i t, Frame a (a.place x) (a.orient (spin k (head (u-1)))) i t := by
  exact align (a.symmetry.comp (spin_move k)) (t:=u-1) (v:=mirrorX Sector.B) (w:=mirrorX C)
    rfl (.inl rfl) (.inr rfl)
    (contact a x p hp (by rw [N_spin,flip.norm,b_norm]) l)
    (contact a x q hq (by rw [N_spin,flip.norm,c_norm]) r)
    ⟨le_rfl,by linarith [strict]⟩
    (fun _ => contact a x e he (by rw [N_spin,far,N_spin,c_norm]) d)

private theorem sloped : spin 5 (head (u-1)) = southwest := by
  rw [show 5 = 4+1 by rfl,spin_sum,spin_four]
  change -cw _ = _
  ext <;> simp [spin,cw,head,u,southwest] <;> nlinarith only [r_sq]

private theorem transverse : spin 1 (head (u-1)) = -southwest := by
  rw [← sloped,show 5 = 4+1 by rfl,spin_sum,spin_four,neg_neg]

private theorem c₁ : spin 1 (mirrorX C) = Sector.B-C := by
  change cw (mirrorX C) = _
  ext <;> simp [cw,mirrorX,Sector.B,C,Model.b,Model.c,u] <;> nlinarith only [r_sq]

private theorem c₅ : spin 5 (mirrorX C) = C-Sector.B := by
  rw [show 5 = 4+1 by rfl,spin_sum,spin_four,c₁,neg_sub]

private theorem b₅ : spin 5 (mirrorX Sector.B) = -Sector.B := by
  rw [show 5 = 4+1 by rfl,spin_sum,spin_four]
  exact congrArg Neg.neg spin_B

private theorem far₁ : spin 1 far = -C := by rw [far,← spin_sum,spin_four]
private theorem far₅ : spin 5 far = C := by rw [far,← spin_sum,spin_eight]

local macro "sites" : tactic => `(tactic| simp [Model.six])
local macro "coords" : tactic => `(tactic|
  (ext <;> simp [p₀,p₁,p₂,p₃,p₄,p₅,Sector.B,C,Model.b,Model.c] <;> ring))

theorem inward_frame (p : a.Inward z f) : ∃ i t, Frame a z f i t := by
  obtain ⟨e,he,rfl,rfl⟩ := p
  simp only [tips,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only
  · exact axial a p₀ p₂ p₁ 0 (by sites) (by sites) (by simp only [spin];coords)
      (by simp only [spin];coords)
  · rw [← sloped]
    exact oblique a p₁ p₀ p₂ p₃ 5 (by sites) (by sites) (by sites)
      (by rw [b₅];coords) (by rw [c₅];coords) (by rw [far₅];coords)
  · rw [← transverse]
    exact oblique a p₂ p₃ p₁ p₀ 1 (by sites) (by sites) (by sites)
      (by change _ = cw (mirrorX Sector.B);rw [spin_B];coords)
      (by rw [c₁];coords) (by rw [far₁];coords)
  · rw [← sloped]
    exact oblique a p₃ p₂ p₄ p₅ 5 (by sites) (by sites) (by sites)
      (by rw [b₅];coords) (by rw [c₅];coords) (by rw [far₅];coords)
  · rw [← transverse]
    exact oblique a p₄ p₅ p₃ p₂ 1 (by sites) (by sites) (by sites)
      (by change _ = cw (mirrorX Sector.B);rw [spin_B];coords)
      (by rw [c₁];coords) (by rw [far₁];coords)
  rw [← spin_four vertical]
  exact axial a p₅ p₃ p₄ 4 (by sites) (by sites) (by rw [spin_four];coords)
    (by rw [spin_four];coords)

end Joint

variable {z : Plane}

theorem Block.inward_at (a : Block) (hz : z ∈ a.sites) : ∃ f, a.Inward z f := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  rw [← check_terminals] at hp
  simp only [Model.six,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,⟨p₀,J₀,Joint.vertical⟩,by simp [Joint.tips],rfl,rfl⟩
  · exact ⟨_,⟨p₁,J₀,Joint.southwest⟩,by simp [Joint.tips],rfl,rfl⟩
  · exact ⟨_,⟨p₂,J₁,-Joint.southwest⟩,by simp [Joint.tips],rfl,rfl⟩
  · exact ⟨_,⟨p₃,J₂,Joint.southwest⟩,by simp [Joint.tips],rfl,rfl⟩
  · exact ⟨_,⟨p₄,J₃,-Joint.southwest⟩,by simp [Joint.tips],rfl,rfl⟩
  exact ⟨_,⟨p₅,J₃,-Joint.vertical⟩,by simp [Joint.tips],rfl,rfl⟩

theorem Incidence.joint_support {s : Finset Plane} {P : List Block} {a b : Block}
    {z : Plane} {f g : V} (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) (za : z ∈ a.sites) (zb : z ∈ b.sites)
    (u : a.Inward z f) (v : b.Inward z g) : Joint.Inside (f+g) := by
  obtain ⟨_,_,m⟩ := Joint.inward_frame u
  obtain ⟨_,_,n⟩ := Joint.inward_frame v
  exact Joint.sum_bound h ha hb ne za zb m n

end
end Oct.Lattice.Assembly
