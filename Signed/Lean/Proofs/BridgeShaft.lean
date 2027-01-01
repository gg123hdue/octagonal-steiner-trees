import BridgeRoot
import BridgeReal
/-! Transporting the signed tangent frame under rerooting, normalization and reflection. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)

variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
variable {e : M ⊕ J} {x y : Node M J}

/-- Sign of the three rays pointing *away* from an interior station,
or of the single inward ray for a terminal. -/
def polarity (T : Topology M J) : Node M J → ℝ
  | none => T.sgn (T.outgoing none)
  | some e => -T.sgn e

theorem polarity_unit (T : Topology M J) (x : Node M J) : polarity T x * polarity T x = 1 := by
  cases x <;> simp [polarity,T.unit]

theorem parent_polarity (T : Topology M J) (e : M ⊕ J) : polarity T (T.parent e) = T.sgn e := by
  obtain ⟨p,rfl⟩ := T.outgoing.surjective e
  rcases p with _|⟨j,b⟩
  · simp [Motion.Tree.parent,polarity]
  · simp [Motion.Tree.parent,polarity,T.flip]

theorem Across.switch (h : Across T e x y) : polarity T y = - polarity T x := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [parent_polarity,polarity];simp

theorem Across.vector (h : Across T e x y) (t : ℝ) (l : M ⊕ J → ℝ) :
    T.nodePoint t l y - T.nodePoint t l x = (polarity T x * l e) • ray t (T.colour e) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [←neg_sub,T.difference,polarity,neg_mul,neg_smul]
    rfl
  · rw [T.difference,parent_polarity]
    rfl

def cycle : Colour ≃ Colour where
  toFun i := ⟨(i.val+1)%3, by omega⟩
  invFun i := ⟨(i.val+2)%3, by omega⟩
  left_inv i := by apply Fin.ext;change ((i.val+1)%3+2)%3=i.val;omega
  right_inv i := by apply Fin.ext;change ((i.val+2)%3+1)%3=i.val;omega

def flip : Colour ≃ Colour where
  toFun i := ⟨2-i.val,by omega⟩
  invFun i := ⟨2-i.val,by omega⟩
  left_inv i := by apply Fin.ext;change 2-(2-i.val)=i.val;omega
  right_inv i := by apply Fin.ext;change 2-(2-i.val)=i.val;omega

def palette (t : ℝ) (mirror : Bool) : Colour ≃ Colour :=
  (if t=0 then Equiv.refl Colour else cycle).trans
    (if mirror then flip else Equiv.refl Colour)

abbrev V := ℝ × ℝ
def standard (t : ℝ) (ref : Bool) (x : V) := reflect ref (if t=0 then x else -cw x)

theorem standard_move (t : ℝ) (ref : Bool) : Move (standard t ref) := by
  have d : Move (fun x => if t=0 then x else -cw x) := by
    by_cases ht : t=0
    · simp only [ht,ite_true];exact Move.base
    · simp only [ite_eq_right ht];exact neg_move.comp cw_move
  cases ref
  · exact d
  · exact d.ref

theorem endpoint (c : Colour) : -cw (ray 1 c) = ray 0 (cycle c) := by
  fin_cases c <;> ext <;>
    norm_num [cycle,ray,cw,u] <;> nlinarith only [r_sq]

theorem mirror_endpoint (c : Colour) : mirror (ray 0 c) = ray 0 (flip c) := by
  fin_cases c <;> ext <;> norm_num [mirror,flip,ray]

theorem pure (t : ℝ) (ref : Bool) (ht : t=0 ∨ t=1) (c : Colour) :
    standard t ref (ray t c) = ray 0 (palette t ref c) := by
  rcases ht with rfl|rfl <;> cases ref <;>
    simp [standard,palette,reflect,endpoint,mirror_endpoint]

theorem standard_smul (t : ℝ) (ref : Bool) (a : ℝ) (z : V) :
    standard t ref (a • z) = a • standard t ref z := by
  have hom : (if t=0 then a • z else -cw (a • z)) = a • (if t=0 then z else -cw z) := by
    split <;> simp [cw_smul]
  have ref_smul (z : V) : reflect ref (a • z) = a • reflect ref z := by
    cases ref <;> ext <;> simp [reflect,mirror]
  rw [standard,hom,standard,ref_smul]

theorem sign_choice {c : ℝ} (eq : c*c=1) : c=1 ∨ c= -1 := by
  have h : (c-1)*(c+1) = 0 := by linarith
  rcases mul_eq_zero.mp h with t|t
  · exact .inl (by linarith)
  · exact .inr (by linarith)

def rectify (T : Topology M J) (pivot : Node M J) (t : ℝ) (ref : Bool) (z : V) :=
  polarity T pivot • standard t ref z

theorem rectify_move (T : Topology M J) (pivot : Node M J) (t : ℝ) (ref : Bool) :
    Move (rectify T pivot t ref) := by
  unfold rectify
  rcases sign_choice (polarity_unit T pivot) with h|h
  · simp only [h,one_smul];exact standard_move t ref
  · simp only [h,neg_one_smul];exact neg_move.comp (standard_move t ref)

def positive (T : Topology M J) (pivot x : Node M J) : Bool :=
  decide (polarity T pivot * polarity T x = 1)

theorem sign_value (T : Topology M J) (pivot x : Node M J) :
    polarity T pivot * polarity T x = if positive T pivot x then 1 else -1 := by
  have h : (polarity T pivot*polarity T x)*(polarity T pivot*polarity T x)=1 := by
    rw [mul_mul_mul_comm,polarity_unit,polarity_unit,one_mul]
  rcases sign_choice h with h|h <;> norm_num [positive,h]

theorem Across.opposite (h : Across T e x y) (pivot : Node M J) :
    positive T pivot y = !positive T pivot x := by
  simp only [positive,h.switch,mul_neg]
  rw [sign_value]
  cases positive T pivot x <;> norm_num

end Oct.Bridge.Rooted
