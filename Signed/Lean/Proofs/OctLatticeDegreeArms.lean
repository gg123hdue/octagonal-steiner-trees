import OctLatticeDegreeGap

/-! The Model.six actual terminal rods, with two contact witnesses for each orientation. -/

set_option autoImplicit false
namespace Oct.Lattice.Assembly
noncomputable section
open Marked Finset Motion.PlaneLift Sector Model
open scoped Classical

/-- The rod starts at z, pointing along the i-th clockwise octagonal ray from north. -/
def Block.Arm (a : Block) (z : Plane) (i : ℕ) : Prop :=
  ∃ y : Plane, (z,y) ∈ a.rods ∧ ∃ t : ℝ, 0 < t ∧ y.pt-z.pt = t • spin i north

namespace Degree

variable {a : Block} {z x y : Plane} {v w : V}

private theorem normalize {F : V → V} (m : Move F) (l : Left v) (r : Right w)
    (p : a.Contact z (F v)) (q : a.Contact z (F w))
    (rod : ∃ y : Plane, (z,y) ∈ a.rods ∧ ∃ t : ℝ, 0 < t ∧ y.pt-z.pt = t • F north) :
    ∃ i, Fan a z i ∧ a.Arm z i := by
  obtain ⟨k,e,_,f⟩ := m.frame
  obtain ⟨y,h,t,pos,g⟩ := rod
  rw [f] at p q g
  cases e
  · exact ⟨k%8,⟨by omega,⟨v,l,by rw [spin_mod8]; exact p⟩,
      ⟨w,r,by rw [spin_mod8]; exact q⟩⟩,y,h,t,pos,by rw [spin_mod8]; exact g⟩
  have refl (u : V) : reflect true u = spin 6 (mirrorX u) := by
    rw [show 6 = 2+4 by rfl,spin_sum,spin_four,spin_two]
    simp [reflect,mirror,mirrorX]
  rw [refl,← spin_sum] at p q g
  rw [flip_north] at g
  have l' : Right (mirrorX v) := by rcases l with rfl|rfl <;> simp [Right]
  have r' : Left (mirrorX w) := by rcases r with rfl|rfl <;> simp [Left]
  exact ⟨(k+6)%8,⟨by omega,⟨_,r',by rw [spin_mod8];exact q⟩,
    ⟨_,l',by rw [spin_mod8];exact p⟩⟩,y,h,t,pos,by rw [spin_mod8]; exact g⟩

private theorem model (a : Block) (x y p q : Plane) (k : ℕ) (t : ℝ)
    (l : Left v) (r : Right w) (pos : 0 < t)
    (rod : (x,y) ∈ Model.arms) (hp : p ∈ Model.six) (hq : q ∈ Model.six)
    (d : y.pt-x.pt = t • spin k north)
    (e : p.pt-x.pt = spin k v) (f : q.pt-x.pt = spin k w) :
    ∃ i, Fan a (a.place x) i ∧ a.Arm (a.place x) i := by
  have site {p : Plane} (hp : p ∈ Model.six) : a.place p ∈ a.sites :=
    mem_image.mpr ⟨_,check_terminals ▸ hp,rfl⟩
  have diff (p : Plane) : (a.place p).pt - (a.place x).pt = a.scale • a.orient (p.pt-x.pt) := by
    simp only [Block.place,add_sub_add_left_eq_sub,← smul_sub,a.symmetry.sub]
  have hl : N v = 1 := by
    rcases l with rfl|rfl
    · exact (flip.norm _).trans b_norm
    exact c_norm
  have hr : N w = 1 := by
    rcases r with rfl|rfl
    · exact b_norm
    exact (flip.norm _).trans c_norm
  apply normalize (a.symmetry.comp (spin_move k)) l r
  · exact ⟨by rw [a.symmetry.norm,N_spin,hl],_,site hp,by rw [diff,e]⟩
  · exact ⟨by rw [a.symmetry.norm,N_spin,hr],_,site hq,by rw [diff,f]⟩
  exact ⟨a.place y,List.mem_map.mpr ⟨(x,y),check_arms ▸ rod,rfl⟩,
    a.scale*t,mul_pos a.pos pos,by rw [diff,d,a.symmetry.scalar,mul_smul]⟩

private theorem diagonal_B : spin 5 (mirrorX Sector.B) = -Sector.B := by
  rw [show 5 = 4+1 by rfl,spin_sum,spin_four]
  exact congrArg Neg.neg spin_B

private theorem diagonal_C : spin 1 (mirrorX C) = Sector.B-C := by
  change cw _ = _
  ext <;> simp [spin,cw,mirrorX,Sector.B,C,Model.b,Model.c,u] <;> nlinarith only [r_sq]

private theorem reverse_C : spin 5 (mirrorX C) = C-Sector.B := by
  rw [show 5 = 4+1 by rfl,spin_sum,spin_four,diagonal_C,neg_sub]

local macro "sites" : tactic => `(tactic| simp [Model.six])
local macro "coords" : tactic => `(tactic|
  (ext <;> simp [p₀,p₁,p₂,p₃,p₄,p₅,J₀,J₁,J₂,J₃,Model.w,Model.b,Model.c,north,
    Sector.B,C,u] <;> ring))

theorem arms_at (a : Block) (hz : z ∈ a.sites) : ∃ i, Fan a z i ∧ a.Arm z i := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  rw [← check_terminals] at hp
  simp only [Model.six,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · apply model a p₀ J₀ p₂ p₁ 0 (1/2) (v:=C) (w:=Sector.B)
      (.inr rfl) (.inl rfl) (by norm_num) (by simp [Model.arms]) (by sites) (by sites)
    all_goals (simp only [spin]; coords)
  · apply model a p₁ J₀ p₀ p₂ 5 (1/2) (v:=mirrorX Sector.B) (w:=mirrorX C)
      (.inl rfl) (.inr rfl) (by norm_num) (by simp [Model.arms]) (by sites) (by sites)
    · rw [show 5 = 4+1 by rfl,spin_sum,spin_four]; change _ = (_ : ℝ) • (-cw north)
      simp only [cw]; coords
    · rw [diagonal_B]; coords
    rw [reverse_C]; coords
  · apply model a p₂ J₁ p₃ p₁ 1 (1/4) (v:=mirrorX Sector.B) (w:=mirrorX C)
      (.inl rfl) (.inr rfl) (by norm_num) (by simp [Model.arms]) (by sites) (by sites)
    · change _ = (_ : ℝ) • cw north
      simp only [cw]; coords
    · change _ = cw (mirrorX Sector.B)
      rw [spin_B]; coords
    rw [diagonal_C]; coords
  · apply model a p₃ J₂ p₂ p₄ 5 (1/4) (v:=mirrorX Sector.B) (w:=mirrorX C)
      (.inl rfl) (.inr rfl) (by norm_num) (by simp [Model.arms]) (by sites) (by sites)
    · rw [show 5 = 4+1 by rfl,spin_sum,spin_four]; change _ = (_ : ℝ) • (-cw north)
      simp only [cw]; coords
    · rw [diagonal_B]; coords
    rw [reverse_C]; coords
  · apply model a p₄ J₃ p₅ p₃ 1 (1/2) (v:=mirrorX Sector.B) (w:=mirrorX C)
      (.inl rfl) (.inr rfl) (by norm_num) (by simp [Model.arms]) (by sites) (by sites)
    · change _ = (_ : ℝ) • cw north
      simp only [cw]; coords
    · change _ = cw (mirrorX Sector.B)
      rw [spin_B]; coords
    rw [diagonal_C]; coords
  apply model a p₅ J₃ p₃ p₄ 4 (1/2) (v:=C) (w:=Sector.B)
    (.inr rfl) (.inl rfl) (by norm_num) (by simp [Model.arms]) (by sites) (by sites)
  all_goals (rw [spin_four]; coords)

end Degree
end
end Oct.Lattice.Assembly
