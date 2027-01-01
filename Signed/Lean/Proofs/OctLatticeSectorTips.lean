import OctLatticeSector

/-!
The six boundary tips and their available displacement pairs in model coordinates.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

namespace Sector

open Skeleton (Id At Tip Adj bill)

/-- The four possible inward terminal directions in the reference model.
A simultaneous inversion exchanges the two ends of the model. -/
inductive Local (S : V → Prop) : V → Prop
  | n (b : S B) (c : S C) : Local S north
  | w (b : S (-B)) (c : S C) : Local S west
  | s (b : S (-B)) (c : S (-C)) : Local S (-north)
  | e (b : S B) (c : S (-C)) : Local S (-west)

def nearTip (i : Id) (x : V) := ∃ j, Tip j ∧ At j - At i = x

local instance (i j : Id) : Decidable (Adj i j) := by unfold Skeleton.Adj;infer_instance
local instance (i : Id) : Decidable (Tip i) := by unfold Skeleton.Tip;infer_instance

private theorem root_pairs : ∀ i j : Id, Tip i → Adj i j →
    (i,j) ∈ ([(0,6),(1,6),(2,7),(3,8),(4,9),(5,9)] : List (Id × Id)) := by
  decide +kernel

private theorem contact (i j : Id) (d : V) (h : Tip j) (k : At j - At i = d) :
    nearTip i d := ⟨_,h,k⟩

local macro "model_coords" : tactic => `(tactic|
  (ext <;> simp [At,Skeleton.site,Model.p₀,Model.p₁,Model.p₂,Model.p₃,Model.p₄,Model.p₅,
     Model.J₀,Model.J₁,Model.J₂,Model.J₃,Model.w,B,C,Model.b,Model.c,west,north,u] <;> ring))

theorem root {i j : Id} (h : Tip i) (adj : Adj i j) :
    ∃ z, At j - At i = bill i j • z ∧ Local (nearTip i) z := by

  have p := root_pairs i j h adj
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨north,?_,.n (contact _ 1 _ (by decide) (by model_coords))
      (contact _ 2 _ (by decide) (by model_coords))⟩
    change At 6 - At 0 = (1/2:ℝ) • north
    model_coords
  · refine ⟨west,?_,.w (contact _ 0 _ (by decide) (by model_coords))
      (contact _ 3 _ (by decide) (by model_coords))⟩
    change At 6 - At 1 = (1/2:ℝ) • west
    model_coords
  · refine ⟨(-west),?_,.e (contact _ 3 _ (by decide) (by model_coords))
      (contact _ 0 _ (by decide) (by model_coords))⟩
    change At 7 - At 2 = (1/4:ℝ) • (-west)
    model_coords
  · refine ⟨west,?_,.w (contact _ 2 _ (by decide) (by model_coords))
      (contact _ 5 _ (by decide) (by model_coords))⟩
    change At 8 - At 3 = (1/4:ℝ) • west
    model_coords
  · refine ⟨(-west),?_,.e (contact _ 5 _ (by decide) (by model_coords))
      (contact _ 2 _ (by decide) (by model_coords))⟩
    change At 9 - At 4 = (1/2:ℝ) • (-west)
    model_coords
  · refine ⟨(-north),?_,.s (contact _ 4 _ (by decide) (by model_coords))
      (contact _ 3 _ (by decide) (by model_coords))⟩
    change At 9 - At 5 = (1/2:ℝ) • (-north)
    model_coords

end Sector

end Assembly

end
end Oct.Lattice
