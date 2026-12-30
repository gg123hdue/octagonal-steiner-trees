import Dual
import Weight
import Four
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]


structure Site (R : Type) where
  x : R
  y : R

def Work (r : R) (f : Pt) (X Y : Site R) := pay r f (X.x - Y.x) (X.y - Y.y)
def Dir (r : R) (X Y : Site R) (i : Nat) := proj r (X.x - Y.x) (X.y - Y.y) i

theorem balance_sum (r : R) (X Y Z W P T : Site R) (a b c d e f : Pt) :
    Work r a X Y + Work r b X Z + Work r c X W +
    Work r d Y Z + Work r e Y W + Work r f Z W =
    Work r (add (add a b) c) X P + Work r (sub (add d e) a) Y P +
    Work r (sub f (add b d)) Z T + Work r (add (add c e) f) T W +
    Work r (add (add b c) (add d e)) P T := by
  simp only [Work, pay, add, sub, add_value, sub_value]
  grind

theorem work_of_dir (r : R) (hr : r*r = 2) (w : Q) (X Y : Site R) (i : Nat)
    (x : R) (h : Dir r X Y i = x) :
    Work r (force w i) X Y = value r w * x := by
  unfold Work
  rw [force_value r hr]
  rw [← h]
  rfl
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def Arm (r : R) (X Y : Site R) (v : R) : Prop := Bound r (X.x-Y.x) (X.y-Y.y) v
def Distance (r : R) (X Y : Site R) (v : R) : Prop := Cost r (X.x-Y.x) (X.y-Y.y) v

theorem work_le (r : R) (hr : r*r=2) (hp : 0 ≤ r) (f : Pt)
    (h : dualUnit f = true) (X Y : Site R) (l : R) (arm : Arm r X Y l) :
    Work r f X Y ≤ 28*l := pay_le r hr hp f h _ _ l arm

theorem tree_payment (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (X Y Z W P T : Site R) (A B C D E : R)
    (hA : Arm r X P A) (hB : Arm r Y P B) (hC : Arm r Z T C)
    (hD : Arm r T W D) (hE : Arm r P T E)
    (a b c d e f : Pt) (h : dualUnit (add (add a b) c) = true ∧
      dualUnit (sub (add d e) a) = true ∧ dualUnit (sub f (add b d)) = true ∧
      dualUnit (add (add c e) f) = true ∧ dualUnit (add (add b c) (add d e)) = true) :
    Work r a X Y + Work r b X Z + Work r c X W +
    Work r d Y Z + Work r e Y W + Work r f Z W ≤ 28*(A+B+C+D+E) := by
  rw [balance_sum r X Y Z W P T]
  obtain ⟨a0,b0,c0,d0,e0⟩ := h
  have pA := work_le r hr hp _ a0 X P A hA
  have pB := work_le r hr hp _ b0 Y P B hB
  have pC := work_le r hr hp _ c0 Z T C hC
  have pD := work_le r hr hp _ d0 T W D hD
  have pE := work_le r hr hp _ e0 P T E hE
  grind


/-- A rooted description of a binary connection. If one terminal is a
    junction, or the two junctions coincide, an arm may have length zero.
    Only one supporting functional is required for the first pair. -/
def BinaryBound (r : R) (k : Nat) : Prop :=
  ∀ (X Y Z W P T : Site R) (A B C D E a b c d e f m : R),
    Arm r X P A → Arm r Y P B → Arm r Z T C → Arm r T W D → Arm r P T E →
    Dir r X Y k = a → Distance r X Z b → Distance r X W c →
    Distance r Y Z d → Distance r Y W e → Distance r Z W f →
    0 ≤ m → SpanningLower m a b c d e f →
    (15+2*r)*m ≤ 21*(A+B+C+D+E)

theorem normalized (r : R) (hr : r*r=2) (hp : 0 ≤ r) : BinaryBound r 0 := by
  intro X Y Z W P T A B C D E a b c d e f m hA hB hC hD hE ha hb hc hd he hf hm ht
  obtain ⟨i,hi⟩ := hb.2
  obtain ⟨j,hj⟩ := hc.2
  obtain ⟨k,hk⟩ := hd.2
  obtain ⟨l,hl⟩ := he.2
  obtain ⟨n,hn⟩ := hf.2
  obtain ⟨w,hw,hw'⟩ := four_supports i j k l n
  have lower := charge r hr hp w hw a b c d e f m hm ht
  simp only [balanced, Bool.and_eq_true, and_assoc] at hw'
  have upper := tree_payment r hr hp X Y Z W P T A B C D E hA hB hC hD hE
    (force w.a 0) (force w.b i.val) (force w.c j.val) (force w.d k.val)
    (force w.e l.val) (force w.f n.val) hw'
  rw [work_of_dir r hr w.a X Y 0 a ha, work_of_dir r hr w.b X Z i.val b hi,
      work_of_dir r hr w.c X W j.val c hj, work_of_dir r hr w.d Y Z k.val d hk,
      work_of_dir r hr w.e Y W l.val e hl, work_of_dir r hr w.f Z W n.val f hn] at upper
  unfold Pay6 at lower
  grind

end Four
