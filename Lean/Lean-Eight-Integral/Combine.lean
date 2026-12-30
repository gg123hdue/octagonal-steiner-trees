import Round
open Std Lean.Grind
namespace Four
namespace Lattice
open Lean.Grind.OrderedRing
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]


/-- A lower bound, written as a.z + c >= 0. -/
structure Lin where
  a : Vec
  c : Int

def calcL (z : Vec) (h : Lin) := scal h.a z + h.c

def origin : Lin := ⟨⟨0,0,0,0,0,0,0⟩,0⟩

def accum (h : Lin) (m : Nat) (g : Lin) : Lin :=
  ⟨⟨h.a.a+(m:Int)*g.a.a,
    h.a.b+(m:Int)*g.a.b,
    h.a.c+(m:Int)*g.a.c,
    h.a.d+(m:Int)*g.a.d,
    h.a.e+(m:Int)*g.a.e,
    h.a.f+(m:Int)*g.a.f,
    h.a.g+(m:Int)*g.a.g⟩, h.c+(m:Int)*g.c⟩

def holds (z : Vec) (l : List Lin) : Prop := ∀ h ∈ l, 0 ≤ calcL z h
theorem holds_cons (z : Vec) (g : Lin) (l : List Lin) :
    holds z (g::l) ↔ (0 ≤ calcL z g ∧ holds z l) := by
  simp [holds]

def combine (l : List Lin) : List (Nat × Nat) → Lin
  | [] => origin
  | (j,m)::q => accum (combine l q) m (l[j]?.getD origin)

theorem combination (z : Vec) (l : List Lin) (h : holds z l) (q : List (Nat × Nat)) :
    0 ≤ calcL z (combine l q) := by
  induction q with
  | nil => simp [calcL,combine,origin,scal]
  | cons v q ih =>
    rcases v with ⟨j,m⟩
    have hu : 0 ≤ calcL z (l[j]?.getD origin) := by
      by_cases k : j < l.length
      · simpa [List.getElem?_eq_getElem k] using h _ (List.getElem_mem k)
      · simp [List.getElem?_eq_none (by omega : l.length ≤ j),calcL,origin,scal]
    have hu' := Int.mul_nonneg (Int.natCast_nonneg m) hu
    change 0 ≤ calcL z (accum (combine l q) m (l[j]?.getD origin))
    simp only [calcL,scal,accum] at ih hu' ⊢
    grind

def neg (h : Lin) : Bool :=
  decide (h.c < 0) && decide (h.a.a ≤ 0) &&
  decide (h.a.b ≤ 0) &&
  decide (h.a.c ≤ 0) &&
  decide (h.a.d ≤ 0) &&
  decide (h.a.e ≤ 0) &&
  decide (h.a.f ≤ 0) &&
  decide (h.a.g ≤ 0)

theorem neg_sound (z : Vec) (hz : Weak z) (h : Lin) (ok : neg h = true) :
    calcL z h < 0 := by
  simp only [neg,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨c',a⟩,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := ok
  obtain ⟨A,B,C,D,E,F,G⟩ := hz
  have ha := Int.mul_nonpos_of_nonpos_of_nonneg a A
  have hb := Int.mul_nonpos_of_nonpos_of_nonneg b B
  have hc := Int.mul_nonpos_of_nonpos_of_nonneg c C
  have hd := Int.mul_nonpos_of_nonpos_of_nonneg d D
  have he := Int.mul_nonpos_of_nonpos_of_nonneg e E
  have hf := Int.mul_nonpos_of_nonpos_of_nonneg f F
  have hg := Int.mul_nonpos_of_nonpos_of_nonneg g G
  simp only [calcL,scal]
  omega


deriving instance DecidableEq for Seven
deriving instance DecidableEq for Lin

def restrict (j : Nat) (v s : Int) : Lin :=
  let g : Vec := match j with
    | 0 => ⟨s,0,0,0,0,0,0⟩
    | 1 => ⟨0,s,0,0,0,0,0⟩
    | 2 => ⟨0,0,s,0,0,0,0⟩
    | 3 => ⟨0,0,0,s,0,0,0⟩
    | 4 => ⟨0,0,0,0,s,0,0⟩
    | 5 => ⟨0,0,0,0,0,s,0⟩
    | _ => ⟨0,0,0,0,0,0,s⟩
  ⟨g,-v*s⟩

def lower (j : Nat) (v : Int) := restrict j v 1
def higher (j : Nat) (v : Int) := restrict j v (-1)

theorem choose_side (z : Vec) (j : Nat) (v : Int) :
    0 ≤ calcL z (higher j v) ∨ 0 ≤ calcL z (lower j (v+1)) := by
  unfold higher lower restrict
  split <;> simp [calcL,scal] <;> omega

def pins (p : Vec) : List Lin :=
  [higher 6 p.g,lower 6 p.g,
   higher 5 p.f,lower 5 p.f,
   higher 4 p.e,lower 4 p.e,
   higher 3 p.d,lower 3 p.d,
   higher 2 p.c,lower 2 p.c,
   higher 1 p.b,lower 1 p.b,
   higher 0 p.a,lower 0 p.a]

theorem pins_ok (p z : Vec) (h : holds z (pins p)) : z = p := by
  simp only [holds_cons,pins,calcL,higher,lower,restrict,scal] at h
  cases z
  cases p
  simp only at h
  simp only [Seven.mk.injEq]
  omega

inductive Deriv
  | refute (q : List (Nat × Nat))
  | point
  | branch (j : Nat) (v : Int) (u w : Deriv)

def confirms (p : Vec) (l : List Lin) : Deriv → Bool
  | .refute q => neg (combine l q)
  | .point => decide (l.take 14 = pins p)
  | .branch j v u w => confirms p (higher j v::l) u && confirms p (lower j (v+1)::l) w

theorem confirms_ok (z p : Vec) (hz : Weak z) (l : List Lin) (h : holds z l) (b : Deriv)
    (ok : confirms p l b = true) : z = p := by
  induction b generalizing l with
  | refute q =>
    have h₁ := combination z l h q
    have h₂ := neg_sound z hz _ (show neg (combine l q) = true from ok)
    omega
  | point =>
    simp only [confirms,decide_eq_true_eq] at ok
    apply pins_ok
    rw [←ok]
    intro g hg
    exact h _ (List.mem_of_mem_take hg)
  | branch j v u w a b =>
    simp only [confirms,Bool.and_eq_true] at ok
    rcases choose_side z j v with h'|h'
    · exact a _ ((holds_cons _ _ _).mpr ⟨h',h⟩) ok.1
    · exact b _ ((holds_cons _ _ _).mpr ⟨h',h⟩) ok.2

end Lattice

end Four
