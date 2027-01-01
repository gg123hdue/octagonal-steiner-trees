import OctDirectStandard

/-! A lower bound on the indexed price under a planar similarity. The
retraction is onto the actual terminal type, not onto all graph nodes. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Oct.Unfold
open Oct.Lattice Oct.Marked Oct.Direct Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K L R : Net} {P : List Plane} {x y : Plane}

open Oct.Motion.PlaneLift Oct.Lattice.Assembly
variable {I : Type} [Fintype I] [DecidableEq I] {f : I → Plane}
   {w : Plane → Plane} {c : ℝ}

theorem price_scale (sites : univ.image f = s) (pc : 0 < c)
    (sc : ∀ a b, dist (w a) (w b) = c * dist a b) :
    c * terminalPrice s ≤ MST.price (planeDist (w ∘ f)) univ := by
  let R : I → ↥s := fun i => ⟨f i,sites ▸ mem_image_of_mem f (mem_univ i)⟩
  let F : ↥s → Plane := Subtype.val
  have full : univ.image R = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨j,m,eq⟩ := mem_image.mp (show i.val ∈ univ.image f by rw [sites];exact i.property)
    exact mem_image.mpr ⟨j,m,Subtype.ext eq⟩
  have small (i j : I) :
      planeDist F (R i) (R j) ≤ c⁻¹ * planeDist (w ∘ f) i j + 0 := by
    rw [add_zero,le_inv_mul_iff₀ pc]
    exact (sc (f i) (f j)).symm.le
  have q := MST.price_map_bound (d:=planeDist (w ∘ f)) (e:=planeDist F)
    (fun _ _ => dist_comm _ _) (fun _ _ => dist_comm _ _) R
    (inv_pos.mpr pc).le le_rfl small univ
  rw [full,mul_zero,add_zero,le_inv_mul_iff₀ pc] at q
  exact q

end Oct.Unfold

#print axioms Oct.Unfold.price_scale
