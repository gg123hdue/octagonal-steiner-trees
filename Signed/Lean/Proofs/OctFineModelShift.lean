import OctGridCells

/-! The model is first rotated counterclockwise by a single octant.
Translations through the two original grid axes are then independent. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.GridProof
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch

variable {L : ℝ}

def fineBlock (L : ℝ) (hl : 0<L) (v : V) : Block :=
  ⟨v,L,hl,Lattice.turn,turn_move⟩

def variation (e : Plane × Plane) : ℝ :=
  |axis e.1-axis e.2| + |other e.1-other e.2|

def driftVec (h k : ℝ) : V := (2*(h+k)) • Model.b+(4*(h-k)) • Model.c

theorem translate_pair (x y : Plane) (h k : ℝ) (move : y.pt=x.pt+driftVec h k) :
    axis y=axis x+h ∧ other y=other x+k := by
  have first : axis y=axis x+h := by
    simp only [axis,move,Prod.fst_add,Prod.snd_add,driftVec,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,Model.b,Model.c,q]
    linear_combination ((2*(h+k))/16-(4*(h-k))/16 : ℝ)*r_sq
  have second : skew y = skew x+(h-k) := by
    rw [skew,skew]
    have den : 4*(r-1/2) ≠ 0 := by linarith [r_lo]
    rw [← sub_eq_iff_eq_add',← sub_div,div_eq_iff den]
    simp only [move,Prod.fst_add,Prod.snd_add,driftVec,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,Model.b,Model.c,q]
    linear_combination ((h+k)/2 : ℝ)*r_sq
  constructor
  · exact first
  rw [other,other,first,second];ring

theorem fine_shift (b : Block) (h k : ℝ) :
    ∃ c : Block, c.scale=b.scale ∧ c.orient=b.orient ∧
      ∀ x : Plane, axis (c.place x) = axis (b.place x)+h ∧ other (c.place x) = other (b.place x)+k := by
  let c : Block := ⟨b.base+driftVec h k,b.scale,b.pos,b.orient,b.symmetry⟩
  refine ⟨c,rfl,rfl,fun x => translate_pair _ _ h k ?_⟩
  change b.base+driftVec h k+b.scale • b.orient x.pt =
    b.base+b.scale • b.orient x.pt+driftVec h k
  abel

theorem fine_pick (hl : 0<L) (h k : ℝ) :
    ∃ v : V, ∀ x : Plane, axis ((fineBlock L hl v).place x)=axis ((fineBlock L hl 0).place x)+h ∧
      other ((fineBlock L hl v).place x)=other ((fineBlock L hl 0).place x)+k := by
  refine ⟨driftVec h k,fun x => translate_pair _ _ h k ?_⟩
  simp [Block.place,fineBlock,add_comm]

end Oct.GridProof
#print axioms Oct.GridProof.fine_pick
