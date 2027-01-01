import OctDirectCompassBase
import OctLatticeLayout
import OctSymmetry

/-! All nine edges of a scaled, moved equality block are Euclidean-exact. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Lattice Assembly Marked Motion.PlaneLift Model
open scoped Classical

theorem model_chord {x y : Plane} (m : (x,y) ∈ Six.rods) : chord x y = dist x y := by
  rw [← check_arms] at m
  simp only [Model.arms,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  apply Eucl_eq_N_of_axis
  have eq {a b : ℝ} (h : a = -b) : |a| = |b| := by rw [h,abs_neg]
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals simp only [p₀,p₁,p₂,p₃,p₄,p₅,J₀,J₁,J₂,J₃,Model.w,Model.b,Model.c,
    Prod.fst_zero,Prod.snd_zero,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  all_goals first | left;ring1 | right;right;apply congrArg abs;ring1 |
    right;right;apply eq;ring1

theorem chord_place (a : Block) (x y : Plane) : chord (a.place x) (a.place y) = a.scale * chord x y := by
  simp only [chord,Block.place,add_sub_add_left_eq_sub,← smul_sub,← a.symmetry.sub,
    Eucl_smul,abs_of_pos a.pos]
  rw [Eucl,Eucl,Select.moved_dot a.symmetry]

theorem rod_chord (a : Block) {x y : Plane} (m : (x,y) ∈ a.rods) : chord x y = dist x y := by
  obtain ⟨⟨p,q⟩,arm,r⟩ := List.mem_map.mp m
  change (a.place p,a.place q) = (x,y) at r
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
  rw [chord_place,a.lengths,model_chord arm]

theorem block_chord (a : Block) : weight chord a.rods = weight dist a.rods :=
  weight_eq_of_chords (fun _ _ h => rod_chord a h)

theorem blocks_chord (P : List Block) :
    weight chord (P.flatMap Block.rods) = weight dist (P.flatMap Block.rods) := by
  apply weight_eq_of_chords
  intro x y h
  obtain ⟨a,_,m⟩ := List.mem_flatMap.mp h
  exact rod_chord a m

theorem layout_chord {s : Finset Plane} {L : Matrix} {P : List Block} (_h : Layout s L P) :
    weight chord (P.flatMap Block.rods) = weight dist (P.flatMap Block.rods) := blocks_chord P

theorem layout_price {s : Finset Plane} {L : Matrix} {P : List Block} (h : Layout s L P) :
    weight chord (P.flatMap Block.rods) = steiner dist s := (layout_chord h).trans h.realize

end Oct.Direct

#print axioms Oct.Direct.chord_travel
#print axioms Oct.Direct.compass_of_weight
#print axioms Oct.Direct.chord_between
#print axioms Oct.Direct.layout_chord
#print axioms Oct.Direct.layout_price
