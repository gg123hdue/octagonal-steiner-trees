import OctFineExit
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.GridProof.Fine
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch
variable {i j v w : Grid} {C U : Finset Grid}



open Metric


def middle : Plane := ⟨(1/2 : ℝ) • p₅.pt⟩
def row (x : Plane) := axis x - axis middle
def col (x : Plane) := other x - other middle
def box (x : Plane) (i : Grid) : Prop := |row x - (i.1:ℝ)| ≤ 1/2 ∧ |col x - (i.2:ℝ)| ≤ 1/2
def snap (x : Plane) : Grid := (rounded (row x),rounded (col x))

theorem snap_fits (x : Plane) : box x (snap x) := ⟨round_bound _,round_bound _⟩

theorem row_seg (x y : Plane) (t : ℝ) :
    row (Plane.segmentMap x y t) = row x+t*(row y-row x) := by
  simp only [row,axis,Plane.segmentMap,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  ring

theorem col_seg (x y : Plane) (t : ℝ) :
    col (Plane.segmentMap x y t) = col x+t*(col y-col x) := by
  simp only [col,other,axis,skew,Plane.segmentMap,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  ring

def length (i j : Grid) := |(i.1:ℝ)-j.1|+|(i.2:ℝ)-j.2|
theorem length_nonneg (i j : Grid) : 0 ≤ length i j := add_nonneg (abs_nonneg _) (abs_nonneg _)

def Done (x y : Plane) (i : Grid) (c : ℝ) :=
  c ∈ Set.Icc (0:ℝ) 1 ∧ ∀ t ∈ Set.Icc (0:ℝ) c, box (Plane.segmentMap x y t) i

theorem both (hx : box x i) (hy : box y j) :
    ∃ a b : ℝ, stop (row x) (row y) i.1 j.1 a ∧ stop (col x) (col y) i.2 j.2 b ∧
    ∀ c : ℝ, 0 ≤ c → c ≤ a → c ≤ b → Done x y i c := by
  obtain ⟨a,r0⟩ := exit_axis hx.1 hy.1
  obtain ⟨b,c0⟩ := exit_axis hx.2 hy.2
  refine ⟨a,b,r0,c0,?_⟩
  intro c lo ca cb
  refine ⟨⟨lo,ca.trans r0.1.2⟩,?_⟩
  rintro t ⟨u,w⟩
  unfold box
  rw [row_seg,col_seg]
  exact ⟨r0.2.1 _ ⟨u,w.trans ca⟩,c0.2.1 _ ⟨u,w.trans cb⟩⟩

theorem whole (hx : box x i) (hy : box y i) : Done x y i 1 := by
  obtain ⟨a,b,r0,c0,H⟩ := both hx hy
  exact H 1 zero_le_one (r0.2.2.1 rfl).ge (c0.2.2.1 rfl).ge

theorem advance (hx : box x i) (hy : box y j) (diff : i ≠ j) :
    ∃ c : ℝ, ∃ k : Grid, Done x y i c ∧ Adj i k ∧
      box (Plane.segmentMap x y c) k ∧ length k j+1=length i j := by
  obtain ⟨a,b,r0,c0,H⟩ := both hx hy
  by_cases h : i.1 ≠ j.1 ∧ a ≤ b
  · obtain ⟨k,step,hk,eq⟩ := r0.2.2.2 h.1
    have good := H a r0.1.1 le_rfl h.2
    refine ⟨a,(k,i.2),good,.inr ⟨rfl,step.symm⟩,⟨?_,(good.2 _ ⟨r0.1.1,le_rfl⟩).2⟩,?_⟩
    · rw [row_seg];exact hk
    simp only [length]
    linarith only [eq]
  have nd : i.2 ≠ j.2 := by
    intro e
    exact h ⟨fun r => diff (Prod.ext r e),by rw [c0.2.2.1 e];exact r0.1.2⟩
  have le : b ≤ a := by
    by_cases e : i.1 = j.1
    · rw [r0.2.2.1 e];exact c0.1.2
    exact le_of_not_ge fun u => h ⟨e,u⟩
  obtain ⟨k,step,hk,eq⟩ := c0.2.2.2 nd
  have good := H b c0.1.1 le le_rfl
  refine ⟨b,(i.1,k),good,.inl ⟨rfl,step.symm⟩,⟨(good.2 _ ⟨c0.1.1,le_rfl⟩).1,?_⟩,?_⟩
  · rw [col_seg];exact hk
  simp only [length]
  linarith only [eq]

end Oct.GridProof.Fine
