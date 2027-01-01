import OctLatticeDegree
import OctLatticeForces

/-! The signed nine-rod calibration and its transport to every block. -/

set_option autoImplicit false
namespace Oct.Lattice.Assembly
noncomputable section
open Marked Finset Motion.PlaneLift Sector Model
open scoped Classical

namespace Joint

def vertical : V := (0,1)
def southwest : V := (1/2-r,-1/2)
def southeast : V := (r-1/2,-1/2)

structure Rod where
  src : Plane
  dst : Plane
  load : V

def tips : List Rod :=
  [⟨p₀,J₀,vertical⟩,⟨p₁,J₀,southwest⟩,⟨p₂,J₁,-southwest⟩,
    ⟨p₃,J₂,southwest⟩,⟨p₄,J₃,-southwest⟩,⟨p₅,J₃,-vertical⟩]

def rods : List Rod :=
  tips ++ [⟨J₀,J₁,-southeast⟩,⟨J₁,J₂,vertical⟩,⟨J₂,J₃,-southeast⟩]

theorem balance : vertical + southwest + southeast = 0 := by
  ext <;> simp [vertical,southwest,southeast]; ring

theorem actual : rods.map (fun e => (e.src,e.dst)) = Six.rods := rfl

def Rod.copy (a : Block) (e : Rod) : Rod :=
  ⟨a.place e.src,a.place e.dst,a.orient e.load⟩

theorem copies (a : Block) :
    rods.map (fun e => ((e.copy a).src,(e.copy a).dst)) = a.rods := rfl

/-- An oriented support exposing exactly a nonnegative ray. -/
def Exposes (d f : V) :=
  Supports d f ∧ ∀ x, dot f x = N x → ∃ t : ℝ, 0 ≤ t ∧ x = t • d

theorem isometry {F : V → V} (m : Move F) (v w : V) : dot (F v) (F w) = dot v w := by
  induction m with
  | base => rfl
  | rot _ ih => exact (cw_dot _ _).trans ih
  | ref _ ih => simp only [mirror,dot,neg_mul_neg] at ih ⊢; exact (add_comm _ _).trans ih

theorem Exposes.map {F : V → V} {d f : V} (h : Exposes d f) (m : Move F) :
    Exposes (F d) (F f) := by
  obtain ⟨G,_,_,onto⟩ := m.inverse
  constructor
  · refine ⟨by rw [isometry m,m.norm,h.1.1],?_⟩
    intro x
    rw [← onto x,isometry m,m.norm]
    exact h.1.2 _
  intro x eq
  rw [← onto x,isometry m,m.norm] at eq
  obtain ⟨t,p,k⟩ := h.2 _ eq
  exact ⟨t,p,by rw [← onto x,k,m.scalar]⟩

theorem Exposes.scale {d f : V} {l : ℝ} (h : Exposes d f) (hl : 0 < l) :
    Exposes (l • d) f := by
  have val : dot f (l • d) = l * dot f d := by simp [dot]; ring
  refine ⟨⟨by rw [val,N_smul,abs_of_pos hl,h.1.1],h.1.2⟩,?_⟩
  intro x eq
  obtain ⟨t,p,k⟩ := h.2 _ eq
  exact ⟨t/l,div_nonneg p hl.le,by rw [smul_smul,div_mul_cancel₀ _ hl.ne',k]⟩

def head (t : ℝ) : V := (-t,1)

theorem head_exposes {t : ℝ} (h : |t| < q) : Exposes north (head t) := by
  refine ⟨⟨by simp [north,head,dot,N],polar_y (by simpa using h.le) (by norm_num)⟩,?_⟩
  intro x eq
  have low := N_major_y x
  have l : -t*x.1 ≤ |t| *|x.1| := by simpa only [abs_mul,abs_neg] using le_abs_self (-t*x.1)
  simp only [head,dot,one_mul] at eq
  have zero : x.1 = 0 := by
    by_contra ne
    linarith only [l,low,eq,le_abs_self x.2,mul_lt_mul_of_pos_right h (abs_pos.mpr ne)]
  have pos : 0 ≤ x.2 := by rw [zero,mul_zero,zero_add] at eq; exact eq.symm ▸ N_nonneg _
  exact ⟨x.2,pos,by ext <;> simp [north,zero]⟩

theorem vert : Exposes north vertical := by
  simpa [head,vertical] using head_exposes (t:=0) (by simpa using q_pos)

theorem diag : Exposes west southwest := by
  have bound : |u-1| < q := by rw [abs_of_neg (by linarith [strict] : u-1<0)]; unfold q u; linarith [r_lo]
  have k := (head_exposes bound).map (spin_move 5)
  have ray : spin 5 north = west := by
    rw [show 5 = 4+1 by rfl,spin_sum,spin_four]
    change -cw north = _
    simp [cw,north,west]
  have t : spin 5 (head (u-1)) = southwest := by
    rw [show 5 = 4+1 by rfl,spin_sum,spin_four]
    change -cw _ = _
    ext <;> simp [spin,cw,head,u,southwest] <;> nlinarith only [r_sq]
  rwa [ray,t] at k


theorem reversed {d f : V} (h : Exposes d f) : Exposes (-d) (-f) := h.map neg_move

theorem other : Exposes east southeast := by
  have k := diag.map flip
  rw [flip_west] at k
  have e : mirrorX southwest = southeast := by ext <;> simp [mirrorX,southwest,southeast]
  rwa [e] at k

local macro "measure" : tactic => `(tactic|
  (ext <;> simp [p₀,p₁,p₂,p₃,p₄,p₅,J₀,J₁,J₂,J₃,Model.w,Model.b,Model.c,north,
    west,east,u] <;> ring))

theorem rods_expose {e : Rod} (h : e ∈ rods) : Exposes (e.dst.pt-e.src.pt) e.load := by
  simp only [rods,tips,List.mem_cons,List.not_mem_nil,or_false,List.cons_append,List.nil_append] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only
  · rw [show J₀.pt-p₀.pt = (1/2:ℝ) • north by measure]
    exact vert.scale (by norm_num)
  · rw [show J₀.pt-p₁.pt = (1/2:ℝ) • west by measure]
    exact diag.scale (by norm_num)
  · rw [show J₁.pt-p₂.pt = (1/4:ℝ) • (-west) by measure]
    exact (reversed diag).scale (by norm_num)
  · rw [show J₂.pt-p₃.pt = (1/4:ℝ) • west by measure]
    exact diag.scale (by norm_num)
  · rw [show J₃.pt-p₄.pt = (1/2:ℝ) • (-west) by measure]
    exact (reversed diag).scale (by norm_num)
  · rw [show J₃.pt-p₅.pt = (1/2:ℝ) • (-north) by measure]
    exact (reversed vert).scale (by norm_num)
  · rw [show J₁.pt-J₀.pt = ((1+r)/4) • (-east) by
      ext <;> simp [J₁,J₀,Model.w,east,u] <;> nlinarith only [r_sq]]
    exact (reversed other).scale (by linarith [r_lo])
  · rw [show J₂.pt-J₁.pt = (1/2:ℝ) • north by measure]
    exact vert.scale (by norm_num)
  rw [show J₃.pt-J₂.pt = ((1+r)/4) • (-east) by
    ext <;> simp [J₃,J₂,Model.w,east,u] <;> nlinarith only [r_sq]]
  exact (reversed other).scale (by linarith [r_lo])

theorem calibrated (a : Block) {e : Rod} (h : e ∈ rods) :
    Exposes ((e.copy a).dst.pt - (e.copy a).src.pt) (e.copy a).load := by
  simp only [Rod.copy,Block.place,add_sub_add_left_eq_sub,← smul_sub,← a.symmetry.sub]
  exact ((rods_expose h).map a.symmetry).scale a.pos

end Joint

/-- The support of an actual terminal-to-junction rod, expressed in world coordinates. -/
def Block.Inward (a : Block) (z : Plane) (f : V) : Prop :=
  ∃ e ∈ Joint.tips, a.place e.src = z ∧ a.orient e.load = f

end
end Oct.Lattice.Assembly


