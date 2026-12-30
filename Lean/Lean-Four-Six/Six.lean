import SixCertificate
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]


def amount (r : R) (f : Pt) (X : Site R) := pay r f X.x X.y

theorem work_sub (r : R) (f : Pt) (X Y : Site R) :
    Work r f X Y = amount r f X - amount r f Y := by
  simp only [Work, amount, pay]
  grind

theorem sum_amount (r : R) (f g : Pt) (X : Site R) :
    amount r (add f g) X = amount r f X + amount r g X := by
  simp only [amount, pay, add, add_value]
  grind


theorem zero_amount (r : R) (v : Sext) (h : checkZero (totalForce v) = true) (T : Site R) :
    amount r v.a T + amount r v.b T + amount r v.c T +
    amount r v.d T + amount r v.e T + amount r v.f T = 0 := by
  have h' : amount r (totalForce v) T = 0 := by
    simp only [checkZero, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
    simp only [amount, pay, value, h1, h2, h3, h4]
    grind
  simp only [totalForce, sum_amount] at h'
  grind

def terminalDot (r : R) (v : Sext) (A B C D E F : Site R) :=
  amount r v.a A + amount r v.b B + amount r v.c C +
  amount r v.d D + amount r v.e E + amount r v.f F

theorem dot_eval (r : R) (hr : r*r=2) (v : Sext) (a b c d e f : Nat) :
    value r (edgeScore v a b c d e f) =
    terminalDot r v (X₆ r a) (X₆ r b) (X₆ r c) (X₆ r d) (X₆ r e) (X₆ r f) := by
  simp only [edgeScore, total, add_value, qDot_value r hr, terminalDot, amount, X₆, castSite]
  grind

theorem sum_six (r : R) (star : Bool) (v : Sext)
    (A B C D E F P S T U : Site R)
    (h : checkZero (totalForce v) = true) :
    terminalDot r v A B C D E F =
      Work r v.a A P + Work r v.b B P + Work r v.c C S +
      Work r v.d D (if star then S else T) + Work r v.e E U + Work r v.f F U +
      Work r (add v.a v.b) P (if star then T else S) +
      Work r (add v.e v.f) U T +
      Work r (if star then add v.c v.d else add (add v.a v.b) v.c) S T := by
  have h0 := zero_amount r v h T
  cases star <;> simp [terminalDot, work_sub, sum_amount] <;> grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def NineArms (r : R) (star : Bool) (A B C D E F P S T U : Site R)
    (l m n o p q x y z : R) : Prop :=
  Arm r A P l ∧ Arm r B P m ∧ Arm r C S n ∧ Arm r D (if star then S else T) o ∧
  Arm r E U p ∧ Arm r F U q ∧ Arm r P (if star then T else S) x ∧
  Arm r U T y ∧ Arm r S T z

theorem six_payment (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (star : Bool) (v : Sext) (hv : fit star v = true)
    (A B C D E F P S T U : Site R) (l m n o p q x y z : R)
    (ha : NineArms r star A B C D E F P S T U l m n o p q x y z) :
    terminalDot r v A B C D E F ≤ 28*(l+m+n+o+p+q+x+y+z) := by
  simp only [fit, Bool.and_eq_true, and_assoc] at hv
  obtain ⟨h0,fa,fb,fc,fd,fe,ff,fx,fy,fz⟩ := hv
  obtain ⟨la,lb,lc,ld,le,lf,lx,ly,lz⟩ := ha
  rw [sum_six r star v A B C D E F P S T U h0]
  have wa := work_le r hr hp _ fa _ _ _ la
  have wb := work_le r hr hp _ fb _ _ _ lb
  have wc := work_le r hr hp _ fc _ _ _ lc
  have wd := work_le r hr hp _ fd _ _ _ ld
  have we := work_le r hr hp _ fe _ _ _ le
  have wf := work_le r hr hp _ ff _ _ _ lf
  have wx := work_le r hr hp _ fx _ _ _ lx
  have wy := work_le r hr hp _ fy _ _ _ ly
  have wz := work_le r hr hp _ fz _ _ _ lz
  grind


/-- All label permutations, both unlabelled binary trees, arbitrary junctions
    and all nonnegative upper bounds on the nine actual edge lengths. -/
theorem six_site (r : R) (hr : r*r=2) (hp : 0 < r)
    (star : Bool) (a b c d e f : Nat) (perm : [a,b,c,d,e,f].Perm labels)
    (P S T U : Site R) (l m n o p q x y z : R)
    (ha : NineArms r star (X₆ r a) (X₆ r b) (X₆ r c) (X₆ r d) (X₆ r e) (X₆ r f)
                          P S T U l m n o p q x y z) :
    (if !star && primary a b c e f then 14+2*r else 16+r) ≤ l+m+n+o+p+q+x+y+z := by
  have hp0 : 0 ≤ r := by grind
  obtain ⟨v,hv,h⟩ := covered6 star a b c d e f perm
  have lo := sign_correct r hr hp0 _ h
  have hi := six_payment r hr hp0 star v hv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha
  rw [sub_value, dot_eval r hr] at lo
  unfold lowerTarget at lo
  split at lo <;> simp only [value] at lo <;> grind

#print axioms six_site

end Four
