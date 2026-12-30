import Arith
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- All sixteen (non-triangular) three-edge sets on four labels.
    The variables stand for 01, 02, 03, 12, 13 and 23. -/
def SpanningLower (m a b c d e f : R) : Prop :=
  m ≤ a+b+c ∧
  m ≤ a+b+e ∧
  m ≤ a+b+f ∧
  m ≤ a+c+d ∧
  m ≤ a+c+f ∧
  m ≤ a+d+e ∧
  m ≤ a+d+f ∧
  m ≤ a+e+f ∧
  m ≤ b+c+d ∧
  m ≤ b+c+e ∧
  m ≤ b+d+e ∧
  m ≤ b+d+f ∧
  m ≤ b+e+f ∧
  m ≤ c+d+e ∧
  m ≤ c+d+f ∧
  m ≤ c+e+f

def LowerSix (x a b c d e f : R) : Prop :=
  x ≤ a ∧ x ≤ b ∧ x ≤ c ∧ x ≤ d ∧ x ≤ e ∧ x ≤ f
def LowerFive (y a b c d e f : R) : Prop :=
  (y ≤ b ∧ y ≤ c ∧ y ≤ d ∧ y ≤ e ∧ y ≤ f) ∨
  (y ≤ a ∧ y ≤ c ∧ y ≤ d ∧ y ≤ e ∧ y ≤ f) ∨
  (y ≤ a ∧ y ≤ b ∧ y ≤ d ∧ y ≤ e ∧ y ≤ f) ∨
  (y ≤ a ∧ y ≤ b ∧ y ≤ c ∧ y ≤ e ∧ y ≤ f) ∨
  (y ≤ a ∧ y ≤ b ∧ y ≤ c ∧ y ≤ d ∧ y ≤ f) ∨
  (y ≤ a ∧ y ≤ b ∧ y ≤ c ∧ y ≤ d ∧ y ≤ e)
def LowerCut (z a b c d e f : R) : Prop :=
  (z ≤ a ∧ z ≤ b ∧ z ≤ c) ∨
  (z ≤ a ∧ z ≤ d ∧ z ≤ e) ∨
  (z ≤ b ∧ z ≤ d ∧ z ≤ f) ∨
  (z ≤ c ∧ z ≤ e ∧ z ≤ f) ∨
  (z ≤ b ∧ z ≤ c ∧ z ≤ d ∧ z ≤ e) ∨
  (z ≤ a ∧ z ≤ c ∧ z ≤ d ∧ z ≤ f) ∨
  (z ≤ a ∧ z ≤ b ∧ z ≤ e ∧ z ≤ f)

def Stages (m a b c d e f : R) : Prop :=
  ∃ x y z : R, x ≤ y ∧ y ≤ z ∧ m ≤ x+y+z ∧
    LowerSix x a b c d e f ∧ LowerFive y a b c d e f ∧ LowerCut z a b c d e f

private theorem least2 (a b : R) :
    ∃ z : R, (z ≤ a ∧ z ≤ b) ∧ (z = a ∨ z = b) := by
  by_cases h : a ≤ b
  · exact ⟨a, by grind⟩
  · exact ⟨b, by grind⟩

private theorem least3 (a b c : R) :
    ∃ z : R, (z ≤ a ∧ z ≤ b ∧ z ≤ c) ∧ (z = a ∨ z = b ∨ z = c) := by
  obtain ⟨z,h,g⟩ := least2 a b
  by_cases b0 : z ≤ c
  · exact ⟨z, by grind⟩
  · exact ⟨c, by grind⟩

private theorem least4 (a b c d : R) :
    ∃ z : R, (z ≤ a ∧ z ≤ b ∧ z ≤ c ∧ z ≤ d) ∧ (z = a ∨ z = b ∨ z = c ∨ z = d) := by
  obtain ⟨z,h,g⟩ := least3 a b c
  by_cases b0 : z ≤ d
  · exact ⟨z, by grind⟩
  · exact ⟨d, by grind⟩

private theorem least5 (a b c d e : R) :
    ∃ z : R, (z ≤ a ∧ z ≤ b ∧ z ≤ c ∧ z ≤ d ∧ z ≤ e) ∧ (z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e) := by
  obtain ⟨z,h,g⟩ := least4 a b c d
  by_cases b0 : z ≤ e
  · exact ⟨z, by grind⟩
  · exact ⟨e, by grind⟩

private theorem least6 (a b c d e f : R) :
    ∃ z : R, (z ≤ a ∧ z ≤ b ∧ z ≤ c ∧ z ≤ d ∧ z ≤ e ∧ z ≤ f) ∧ (z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = f) := by
  obtain ⟨z,h,g⟩ := least5 a b c d e
  by_cases b0 : z ≤ f
  · exact ⟨z, by grind⟩
  · exact ⟨f, by grind⟩

/-- Greedy construction expressed through three successive lower thresholds. -/
theorem kruskal (m a b c d e f : R) (hm : SpanningLower m a b c d e f) : Stages m a b c d e f := by
  unfold SpanningLower at hm
  obtain ⟨x,hx,q⟩ := least6 a b c d e f
  rcases q with a0 | a0 | a0 | a0 | a0 | a0
  · obtain ⟨y,hy,w⟩ := least5 b c d e f
    have hxy : x ≤ y := by grind
    have hf : LowerFive y a b c d e f := by unfold LowerFive; grind
    classical
    let z := if m ≤ x+y+y then y else m-x-y
    have hz : y ≤ z ∧ m ≤ x+y+z := by unfold z; split <;> grind
    refine ⟨x,y,z,hxy,hz.1,hz.2,hx,hf,?_⟩
    unfold LowerCut z
    rcases w with h | h | h | h | h <;> split <;> grind
  · obtain ⟨y,hy,w⟩ := least5 a c d e f
    have hxy : x ≤ y := by grind
    have hf : LowerFive y a b c d e f := by unfold LowerFive; grind
    classical
    let z := if m ≤ x+y+y then y else m-x-y
    have hz : y ≤ z ∧ m ≤ x+y+z := by unfold z; split <;> grind
    refine ⟨x,y,z,hxy,hz.1,hz.2,hx,hf,?_⟩
    unfold LowerCut z
    rcases w with h | h | h | h | h <;> split <;> grind
  · obtain ⟨y,hy,w⟩ := least5 a b d e f
    have hxy : x ≤ y := by grind
    have hf : LowerFive y a b c d e f := by unfold LowerFive; grind
    classical
    let z := if m ≤ x+y+y then y else m-x-y
    have hz : y ≤ z ∧ m ≤ x+y+z := by unfold z; split <;> grind
    refine ⟨x,y,z,hxy,hz.1,hz.2,hx,hf,?_⟩
    unfold LowerCut z
    rcases w with h | h | h | h | h <;> split <;> grind
  · obtain ⟨y,hy,w⟩ := least5 a b c e f
    have hxy : x ≤ y := by grind
    have hf : LowerFive y a b c d e f := by unfold LowerFive; grind
    classical
    let z := if m ≤ x+y+y then y else m-x-y
    have hz : y ≤ z ∧ m ≤ x+y+z := by unfold z; split <;> grind
    refine ⟨x,y,z,hxy,hz.1,hz.2,hx,hf,?_⟩
    unfold LowerCut z
    rcases w with h | h | h | h | h <;> split <;> grind
  · obtain ⟨y,hy,w⟩ := least5 a b c d f
    have hxy : x ≤ y := by grind
    have hf : LowerFive y a b c d e f := by unfold LowerFive; grind
    classical
    let z := if m ≤ x+y+y then y else m-x-y
    have hz : y ≤ z ∧ m ≤ x+y+z := by unfold z; split <;> grind
    refine ⟨x,y,z,hxy,hz.1,hz.2,hx,hf,?_⟩
    unfold LowerCut z
    rcases w with h | h | h | h | h <;> split <;> grind
  · obtain ⟨y,hy,w⟩ := least5 a b c d e
    have hxy : x ≤ y := by grind
    have hf : LowerFive y a b c d e f := by unfold LowerFive; grind
    classical
    let z := if m ≤ x+y+y then y else m-x-y
    have hz : y ≤ z ∧ m ≤ x+y+z := by unfold z; split <;> grind
    refine ⟨x,y,z,hxy,hz.1,hz.2,hx,hf,?_⟩
    unfold LowerCut z
    rcases w with h | h | h | h | h <;> split <;> grind

end Four
