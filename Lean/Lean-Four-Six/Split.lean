import Span
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def Pay6 (A B C D E F a b c d e f : R) := A*a+B*b+C*c+D*d+E*e+F*f

def Small (A B C D E F : R) : Prop :=
  0 ≤ A ∧ 3*A ≤ A+B+C+D+E+F ∧
  0 ≤ B ∧ 3*B ≤ A+B+C+D+E+F ∧
  0 ≤ C ∧ 3*C ≤ A+B+C+D+E+F ∧
  0 ≤ D ∧ 3*D ≤ A+B+C+D+E+F ∧
  0 ≤ E ∧ 3*E ≤ A+B+C+D+E+F ∧
  0 ≤ F ∧ 3*F ≤ A+B+C+D+E+F
def Large (A B C D E F : R) : Prop :=
  A+B+C+D+E+F ≤ 3*(A+B+C) ∧
  A+B+C+D+E+F ≤ 3*(A+D+E) ∧
  A+B+C+D+E+F ≤ 3*(B+D+F) ∧
  A+B+C+D+E+F ≤ 3*(C+E+F) ∧
  A+B+C+D+E+F ≤ 3*(B+C+D+E) ∧
  A+B+C+D+E+F ≤ 3*(A+C+D+F) ∧
  A+B+C+D+E+F ≤ 3*(A+B+E+F)

theorem heads (A B C D E F a b c d e f x y : R)
    (hs : Small A B C D E F) (h : LowerSix x a b c d e f)
    (h' : LowerFive y a b c d e f) (hxy : x ≤ y) :
    (A+B+C+D+E+F)*(x + 2*y) ≤ 3 * Pay6 A B C D E F a b c d e f := by
  unfold Pay6
  unfold Small at hs
  unfold LowerSix at h
  unfold LowerFive at h'
  rcases h' with q | q | q | q | q | q
  · have ma := mul_le_mul_of_nonneg_left (show x ≤ a by grind) (show 0 ≤ A by grind)
    have mb := mul_le_mul_of_nonneg_left (show y ≤ b by grind) (show 0 ≤ B by grind)
    have mc := mul_le_mul_of_nonneg_left (show y ≤ c by grind) (show 0 ≤ C by grind)
    have md := mul_le_mul_of_nonneg_left (show y ≤ d by grind) (show 0 ≤ D by grind)
    have me := mul_le_mul_of_nonneg_left (show y ≤ e by grind) (show 0 ≤ E by grind)
    have mf := mul_le_mul_of_nonneg_left (show y ≤ f by grind) (show 0 ≤ F by grind)
    have r := mul_le_mul_of_nonneg_right (show 3*A ≤ A+B+C+D+E+F by grind) (show 0 ≤ y-x by grind)
    grind
  · have ma := mul_le_mul_of_nonneg_left (show y ≤ a by grind) (show 0 ≤ A by grind)
    have mb := mul_le_mul_of_nonneg_left (show x ≤ b by grind) (show 0 ≤ B by grind)
    have mc := mul_le_mul_of_nonneg_left (show y ≤ c by grind) (show 0 ≤ C by grind)
    have md := mul_le_mul_of_nonneg_left (show y ≤ d by grind) (show 0 ≤ D by grind)
    have me := mul_le_mul_of_nonneg_left (show y ≤ e by grind) (show 0 ≤ E by grind)
    have mf := mul_le_mul_of_nonneg_left (show y ≤ f by grind) (show 0 ≤ F by grind)
    have r := mul_le_mul_of_nonneg_right (show 3*B ≤ A+B+C+D+E+F by grind) (show 0 ≤ y-x by grind)
    grind
  · have ma := mul_le_mul_of_nonneg_left (show y ≤ a by grind) (show 0 ≤ A by grind)
    have mb := mul_le_mul_of_nonneg_left (show y ≤ b by grind) (show 0 ≤ B by grind)
    have mc := mul_le_mul_of_nonneg_left (show x ≤ c by grind) (show 0 ≤ C by grind)
    have md := mul_le_mul_of_nonneg_left (show y ≤ d by grind) (show 0 ≤ D by grind)
    have me := mul_le_mul_of_nonneg_left (show y ≤ e by grind) (show 0 ≤ E by grind)
    have mf := mul_le_mul_of_nonneg_left (show y ≤ f by grind) (show 0 ≤ F by grind)
    have r := mul_le_mul_of_nonneg_right (show 3*C ≤ A+B+C+D+E+F by grind) (show 0 ≤ y-x by grind)
    grind
  · have ma := mul_le_mul_of_nonneg_left (show y ≤ a by grind) (show 0 ≤ A by grind)
    have mb := mul_le_mul_of_nonneg_left (show y ≤ b by grind) (show 0 ≤ B by grind)
    have mc := mul_le_mul_of_nonneg_left (show y ≤ c by grind) (show 0 ≤ C by grind)
    have md := mul_le_mul_of_nonneg_left (show x ≤ d by grind) (show 0 ≤ D by grind)
    have me := mul_le_mul_of_nonneg_left (show y ≤ e by grind) (show 0 ≤ E by grind)
    have mf := mul_le_mul_of_nonneg_left (show y ≤ f by grind) (show 0 ≤ F by grind)
    have r := mul_le_mul_of_nonneg_right (show 3*D ≤ A+B+C+D+E+F by grind) (show 0 ≤ y-x by grind)
    grind
  · have ma := mul_le_mul_of_nonneg_left (show y ≤ a by grind) (show 0 ≤ A by grind)
    have mb := mul_le_mul_of_nonneg_left (show y ≤ b by grind) (show 0 ≤ B by grind)
    have mc := mul_le_mul_of_nonneg_left (show y ≤ c by grind) (show 0 ≤ C by grind)
    have md := mul_le_mul_of_nonneg_left (show y ≤ d by grind) (show 0 ≤ D by grind)
    have me := mul_le_mul_of_nonneg_left (show x ≤ e by grind) (show 0 ≤ E by grind)
    have mf := mul_le_mul_of_nonneg_left (show y ≤ f by grind) (show 0 ≤ F by grind)
    have r := mul_le_mul_of_nonneg_right (show 3*E ≤ A+B+C+D+E+F by grind) (show 0 ≤ y-x by grind)
    grind
  · have ma := mul_le_mul_of_nonneg_left (show y ≤ a by grind) (show 0 ≤ A by grind)
    have mb := mul_le_mul_of_nonneg_left (show y ≤ b by grind) (show 0 ≤ B by grind)
    have mc := mul_le_mul_of_nonneg_left (show y ≤ c by grind) (show 0 ≤ C by grind)
    have md := mul_le_mul_of_nonneg_left (show y ≤ d by grind) (show 0 ≤ D by grind)
    have me := mul_le_mul_of_nonneg_left (show y ≤ e by grind) (show 0 ≤ E by grind)
    have mf := mul_le_mul_of_nonneg_left (show x ≤ f by grind) (show 0 ≤ F by grind)
    have r := mul_le_mul_of_nonneg_right (show 3*F ≤ A+B+C+D+E+F by grind) (show 0 ≤ y-x by grind)
    grind

theorem tails (A B C D E F a b c d e f u : R)
    (hs : Small A B C D E F) (hv : Large A B C D E F) (ho : LowerSix 0 a b c d e f)
    (h : LowerCut u a b c d e f) (hu : 0 ≤ u) :
    (A+B+C+D+E+F)*u ≤ 3 * Pay6 A B C D E F a b c d e f := by
  unfold Pay6
  unfold Small at hs
  unfold Large at hv
  unfold LowerCut at h
  unfold LowerSix at ho
  rcases h with q | q | q | q | q | q | q
  · have ma := mul_le_mul_of_nonneg_left (show u ≤ a by grind) (show 0 ≤ A by grind)
    have mb := mul_le_mul_of_nonneg_left (show u ≤ b by grind) (show 0 ≤ B by grind)
    have mc := mul_le_mul_of_nonneg_left (show u ≤ c by grind) (show 0 ≤ C by grind)
    have md := mul_le_mul_of_nonneg_left (show 0 ≤ d by grind) (show 0 ≤ D by grind)
    have me := mul_le_mul_of_nonneg_left (show 0 ≤ e by grind) (show 0 ≤ E by grind)
    have mf := mul_le_mul_of_nonneg_left (show 0 ≤ f by grind) (show 0 ≤ F by grind)
    have r := mul_le_mul_of_nonneg_right (show A+B+C+D+E+F ≤ 3*(A+B+C) by grind) hu
    grind
  · have ma := mul_le_mul_of_nonneg_left (show u ≤ a by grind) (show 0 ≤ A by grind)
    have mb := mul_le_mul_of_nonneg_left (show 0 ≤ b by grind) (show 0 ≤ B by grind)
    have mc := mul_le_mul_of_nonneg_left (show 0 ≤ c by grind) (show 0 ≤ C by grind)
    have md := mul_le_mul_of_nonneg_left (show u ≤ d by grind) (show 0 ≤ D by grind)
    have me := mul_le_mul_of_nonneg_left (show u ≤ e by grind) (show 0 ≤ E by grind)
    have mf := mul_le_mul_of_nonneg_left (show 0 ≤ f by grind) (show 0 ≤ F by grind)
    have r := mul_le_mul_of_nonneg_right (show A+B+C+D+E+F ≤ 3*(A+D+E) by grind) hu
    grind
  · have ma := mul_le_mul_of_nonneg_left (show 0 ≤ a by grind) (show 0 ≤ A by grind)
    have mb := mul_le_mul_of_nonneg_left (show u ≤ b by grind) (show 0 ≤ B by grind)
    have mc := mul_le_mul_of_nonneg_left (show 0 ≤ c by grind) (show 0 ≤ C by grind)
    have md := mul_le_mul_of_nonneg_left (show u ≤ d by grind) (show 0 ≤ D by grind)
    have me := mul_le_mul_of_nonneg_left (show 0 ≤ e by grind) (show 0 ≤ E by grind)
    have mf := mul_le_mul_of_nonneg_left (show u ≤ f by grind) (show 0 ≤ F by grind)
    have r := mul_le_mul_of_nonneg_right (show A+B+C+D+E+F ≤ 3*(B+D+F) by grind) hu
    grind
  · have ma := mul_le_mul_of_nonneg_left (show 0 ≤ a by grind) (show 0 ≤ A by grind)
    have mb := mul_le_mul_of_nonneg_left (show 0 ≤ b by grind) (show 0 ≤ B by grind)
    have mc := mul_le_mul_of_nonneg_left (show u ≤ c by grind) (show 0 ≤ C by grind)
    have md := mul_le_mul_of_nonneg_left (show 0 ≤ d by grind) (show 0 ≤ D by grind)
    have me := mul_le_mul_of_nonneg_left (show u ≤ e by grind) (show 0 ≤ E by grind)
    have mf := mul_le_mul_of_nonneg_left (show u ≤ f by grind) (show 0 ≤ F by grind)
    have r := mul_le_mul_of_nonneg_right (show A+B+C+D+E+F ≤ 3*(C+E+F) by grind) hu
    grind
  · have ma := mul_le_mul_of_nonneg_left (show 0 ≤ a by grind) (show 0 ≤ A by grind)
    have mb := mul_le_mul_of_nonneg_left (show u ≤ b by grind) (show 0 ≤ B by grind)
    have mc := mul_le_mul_of_nonneg_left (show u ≤ c by grind) (show 0 ≤ C by grind)
    have md := mul_le_mul_of_nonneg_left (show u ≤ d by grind) (show 0 ≤ D by grind)
    have me := mul_le_mul_of_nonneg_left (show u ≤ e by grind) (show 0 ≤ E by grind)
    have mf := mul_le_mul_of_nonneg_left (show 0 ≤ f by grind) (show 0 ≤ F by grind)
    have r := mul_le_mul_of_nonneg_right (show A+B+C+D+E+F ≤ 3*(B+C+D+E) by grind) hu
    grind
  · have ma := mul_le_mul_of_nonneg_left (show u ≤ a by grind) (show 0 ≤ A by grind)
    have mb := mul_le_mul_of_nonneg_left (show 0 ≤ b by grind) (show 0 ≤ B by grind)
    have mc := mul_le_mul_of_nonneg_left (show u ≤ c by grind) (show 0 ≤ C by grind)
    have md := mul_le_mul_of_nonneg_left (show u ≤ d by grind) (show 0 ≤ D by grind)
    have me := mul_le_mul_of_nonneg_left (show 0 ≤ e by grind) (show 0 ≤ E by grind)
    have mf := mul_le_mul_of_nonneg_left (show u ≤ f by grind) (show 0 ≤ F by grind)
    have r := mul_le_mul_of_nonneg_right (show A+B+C+D+E+F ≤ 3*(A+C+D+F) by grind) hu
    grind
  · have ma := mul_le_mul_of_nonneg_left (show u ≤ a by grind) (show 0 ≤ A by grind)
    have mb := mul_le_mul_of_nonneg_left (show u ≤ b by grind) (show 0 ≤ B by grind)
    have mc := mul_le_mul_of_nonneg_left (show 0 ≤ c by grind) (show 0 ≤ C by grind)
    have md := mul_le_mul_of_nonneg_left (show 0 ≤ d by grind) (show 0 ≤ D by grind)
    have me := mul_le_mul_of_nonneg_left (show u ≤ e by grind) (show 0 ≤ E by grind)
    have mf := mul_le_mul_of_nonneg_left (show u ≤ f by grind) (show 0 ≤ F by grind)
    have r := mul_le_mul_of_nonneg_right (show A+B+C+D+E+F ≤ 3*(A+B+E+F) by grind) hu
    grind

end Four
