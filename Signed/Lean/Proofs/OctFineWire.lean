import OctFineStroke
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


def jumps (e : Plane × Plane) := length (snap e.1) (snap e.2)

theorem flip_join (x y : Plane) : Plane.chords.join x y = Plane.chords.join y x := by
  have sub (x y : Plane) : Plane.chords.join x y ⊆ Plane.chords.join y x := by
    rintro _ ⟨t,⟨l,u⟩,rfl⟩
    refine ⟨1-t,⟨by linarith,by linarith⟩,?_⟩
    apply Plane.ext
    ext <;> simp [Plane.segmentMap] <;> ring
  exact Set.Subset.antisymm (sub x y) (sub y x)

theorem rod_part (b : Block) (m : (x,y) ∈ Model.arms) :
    Plane.chords.join (b.place x) (b.place y) ⊆ part b := by
  intro p h
  refine ⟨(b.place x,b.place y),?_,h⟩
  exact List.mem_map.mpr ⟨(x,y),m,rfl⟩

def Wired (b : Block) (E : List (Plane × Plane)) (L : List Plane) : Prop :=
  ∃ C : Finset Grid, tour (part b) C ∧
    (C.card:ℝ) ≤ 1+((push b.place E).map jumps).sum ∧
    (∀ x ∈ L, snap (b.place x) ∈ C) ∧
    ∀ e ∈ push b.place E, Shade C (Plane.chords.join e.1 e.2)

theorem start_wire (b : Block) : Wired b [] [J₃] := by
  have hit := rod_part b (show (J₂,J₃) ∈ Model.arms from by simp [Model.arms])
    (Plane.chords.right _ _)
  exact ⟨_,initial hit,by simp [push],by simp,by simp [push]⟩

theorem wire {E : List (Plane × Plane)} {L : List Plane} (x y : Plane) (g : Wired b E L)
    (my : y ∈ L) (m : (x,y) ∈ Model.arms) : Wired b ((x,y)::E) (x::L) := by
  obtain ⟨C,T,lim,inc,cover⟩ := g
  have h := rod_part b m
  rw [flip_join] at h
  obtain ⟨n,more⟩ := exists_nat_gt (length (snap (b.place y)) (snap (b.place x)))
  obtain ⟨U,out,sub,mx,cost,shade⟩ := stroke T h (snap_fits _) (snap_fits _) (inc _ my) more
  refine ⟨U,out,?_,?_,?_⟩
  · have eq : length (snap (b.place y)) (snap (b.place x)) = jumps (b.place x,b.place y) := by
      simp only [jumps,length]
      rw [abs_sub_comm (↑(snap (b.place y)).1 : ℝ) _,
        abs_sub_comm (↑(snap (b.place y)).2 : ℝ) _]
    rw [eq] at cost
    change (U.card:ℝ) ≤ 1 + (jumps (b.place x,b.place y)::(push b.place E).map jumps).sum
    rw [List.sum_cons];linarith only [cost,lim]
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact mx
    exact sub (inc z hz)
  intro e he
  change e ∈ (b.place x,b.place y)::push b.place E at he
  rcases List.mem_cons.mp he with rfl|he
  · rw [flip_join] at shade;exact shade
  exact (cover e he).grow sub

theorem illustrated (b : Block) :
    ∃ C : Finset Grid, tour (part b) C ∧ (C.card:ℝ) ≤ 1+(b.rods.map jumps).sum ∧
      Shade C (part b) := by
  have h0 := start_wire b
  have h1 := wire J₂ J₃ h0 (by simp) (by simp [Model.arms])
  have h2 := wire J₁ J₂ h1 (by simp) (by simp [Model.arms])
  have h3 := wire J₀ J₁ h2 (by simp) (by simp [Model.arms])
  have h4 := wire p₅ J₃ h3 (by simp) (by simp [Model.arms])
  have h5 := wire p₄ J₃ h4 (by simp) (by simp [Model.arms])
  have h6 := wire p₃ J₂ h5 (by simp) (by simp [Model.arms])
  have h7 := wire p₂ J₁ h6 (by simp) (by simp [Model.arms])
  have h8 := wire p₁ J₀ h7 (by simp) (by simp [Model.arms])
  have h9 := wire p₀ J₀ h8 (by simp) (by simp [Model.arms])
  obtain ⟨C,t,size,_,inc⟩ := h9
  refine ⟨C,t,size,?_⟩
  rintro x ⟨e,he,hx⟩
  exact inc e he x hx

end Oct.GridProof.Fine
#print axioms Oct.GridProof.Fine.illustrated
