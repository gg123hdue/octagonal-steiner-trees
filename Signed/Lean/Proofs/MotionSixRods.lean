import MotionSixMarks

/-! The nine rods of the equality model form a network covering all
six terminals. Their lengths are evaluated in the original norm. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.Bridge.RealGeometry
open scoped Classical
namespace Oct.Motion.PlaneLift.Six

def j₁ := J₀ + W₀
def j₂ := j₁ + J₀
def j₃ := j₂ + W₀

def rods : List (Plane × Plane) :=
  [(⟨0⟩,⟨J₀⟩),(⟨B₀⟩,⟨J₀⟩),(⟨C₀⟩,⟨j₁⟩),(⟨C₀+B₀⟩,⟨j₂⟩),
   (⟨C₀+C₀⟩,⟨j₃⟩),(⟨C₀+C₀+B₀⟩,⟨j₃⟩),(⟨J₀⟩,⟨j₁⟩),(⟨j₁⟩,⟨j₂⟩),(⟨j₂⟩,⟨j₃⟩)]

theorem rods_id : rods = six.rods.map (fun e => (Plane.mk e.1,Plane.mk e.2)) := rfl

theorem network : Network terminals rods := by
  have t₁ : Linked rods ⟨j₁⟩ ⟨J₀⟩ := (linked_edge (by simp [rods])).symm
  have t₂ : Linked rods ⟨j₂⟩ ⟨J₀⟩ := (linked_edge (by simp [rods])).symm.trans t₁
  have t₃ : Linked rods ⟨j₃⟩ ⟨J₀⟩ := (linked_edge (by simp [rods])).symm.trans t₂
  have conn (x : Plane) (hx : x ∈ terminals) : Linked rods x ⟨J₀⟩ := by
    simp [terminals,marks] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact linked_edge (by simp [rods])
    · exact linked_edge (by simp [rods])
    · exact (linked_edge (by simp [rods])).trans t₁
    · exact (linked_edge (by simp [rods])).trans t₂
    · exact (linked_edge (by simp [rods])).trans t₃
    · exact (linked_edge (by simp [rods])).trans t₃
  exact fun x hx y hy => (conn x hx).trans (conn y hy).symm

theorem vert : N J₀ = 1/2 := by norm_num [N,J₀]

theorem diagonal (x y a : ℝ) (hx : |x| = a) (hy : |y| = a) :
    N (x,y) = r*a := by
  simp only [N,q,hx,hy,max_self,min_self]
  ring

theorem half : N (r/4,r/4) = 1/2 := by
  rw [diagonal _ _ (r/4) (abs_of_pos (by linarith [r_lo]))
    (abs_of_pos (by linarith [r_lo]))]
  nlinarith [r_sq]

theorem quarter : N (r/8,r/8) = 1/4 := by
  rw [diagonal _ _ (r/8) (abs_of_pos (by linarith [r_lo]))
    (abs_of_pos (by linarith [r_lo]))]
  nlinarith [r_sq]

theorem middle : N W₀ = (1+r)/4 := by
  unfold W₀
  rw [diagonal _ _ ((2+r)/8) _ (abs_of_pos (by linarith [r_lo]))]
  · nlinarith [r_sq]
  · rw [abs_of_nonpos (by linarith [r_lo])]
    ring

theorem cost : weight dist rods = Oct.alpha * 5 := by
  have b : B₀ - J₀ = (r/4,r/4) := by ext <;> simp [B₀,J₀]
  have c : C₀ - j₁ = -(r/8,r/8) := by ext <;> simp [C₀,j₁,J₀,W₀] <;> ring
  have d : C₀ + B₀ - j₂ = (r/8,r/8) := by ext <;> simp [C₀,B₀,j₂,j₁,J₀,W₀] <;> ring
  have e : C₀ + C₀ - j₃ = -(r/4,r/4) := by ext <;> simp [C₀,j₃,j₂,j₁,J₀,W₀] <;> ring
  have f : C₀ + C₀ + B₀ - j₃ = J₀ := by ext <;> simp [C₀,B₀,j₃,j₂,j₁,J₀,W₀] <;> ring
  have g : J₀ - j₁ = -W₀ := by unfold j₁;abel
  have h : j₁ - j₂ = -J₀ := by unfold j₂;abel
  have i : j₂ - j₃ = -W₀ := by unfold j₃;abel
  simp only [rods,weight_cons,weight_nil,Plane.dist_def,b,c,d,e,f,g,h,i,zero_sub,N_neg,
    vert,half,quarter,middle,Oct.alpha]
  ring

theorem upper : steiner dist terminals ≤ Oct.alpha * terminalPrice terminals := by
  rw [price,← cost]
  exact steiner_le travel network

end Oct.Motion.PlaneLift.Six
