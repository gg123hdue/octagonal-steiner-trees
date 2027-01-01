import OctLatticeTransport
import OctLatticeResidual
import OctLatticeArc

/-!
Corrected angular measurements and path composition.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset
namespace Wind
variable {V : Type} {D : Complex V}
    {p q : V → Vec}

structure Ray (V : Type) where
  face : Finset V
  v : Vec

def Ray.rev (x : Ray V) : Ray V := ⟨x.face,-x.v⟩

namespace Gauge
variable (G : Gauge D p q)

def out (x : Ray V) := G.lift x.face x.v
def phase (x : Ray V) := residual x.v - 4 * (G.offset x.face x.v : ℝ)
def Accounts (x y : Ray V) (d : ℤ) (s : ℝ) :=
  s = 4*(d:ℝ) + G.phase y - G.phase x
def Angle (x y : Ray V) (s : ℝ) :=
  G.Accounts x y (count (G.out x) (G.out y)) s

variable {G} {x y z : Ray V} {d e : ℤ} {s t : ℝ}

theorem out_rev (G : Gauge D p q) (x : Ray V) : G.out x.rev = -G.out x := G.neg _ _

theorem phase_rev (G : Gauge D p q) (x : Ray V) : G.phase x.rev = G.phase x := by
  simp only [phase,Ray.rev,res_neg,even]

theorem Accounts.add (h : G.Accounts x y d s) (k : G.Accounts y z e t) :
    G.Accounts x z (d+e) (s+t) := by
  unfold Accounts at *
  rw [h,k,Int.cast_add]
  ring

theorem single (G : Gauge D p q) (h : Step D p x.face x.v y.face y.v) :
    G.Angle x y (delta x.v y.v) := by
  have e := congrArg (fun d : ℤ => (d:ℝ)) (G.step h)
  rw [Int.cast_sub,Int.cast_sub] at e
  unfold Angle Accounts phase out delta
  linarith

theorem corner (G : Gauge D p q) (h : Step D p x.face x.v y.face y.v)
    (k : Corner x.v y.v s) : G.Angle x y s := by
  rw [← formula k]
  exact G.single h

theorem Angle.add {n : Vec} (h : G.Angle x y s) (k : G.Angle y z t)
    (a : 0 < det n (G.out x)) (b : 0 < det n (G.out y)) (c : 0 < det n (G.out z)) :
    G.Angle x z (s+t) := by
  unfold Angle at *
  rw [← in_half a b c]
  exact h.add k

theorem Angle.rev (h : G.Angle x y s) : G.Angle y x (-s) := by
  unfold Angle Accounts at *
  rw [antisymm (G.out x) (G.out y),Int.cast_neg,h]
  ring

theorem Angle.both (h : G.Angle x y s) : G.Angle x.rev y.rev s := by
  unfold Angle Accounts at *
  rwa [out_rev,out_rev,both_neg,phase_rev,phase_rev]

theorem Angle.neutral (G : Gauge D p q) (x : Ray V) : G.Angle x x 0 := by
  simp [Angle,Accounts,count_self]

theorem Angle.same (G : Gauge D p q) (h : Step D p x.face x.v y.face y.v)
    (k : x.v = y.v) : G.Angle x y 0 := by
  have e := G.single h
  rwa [k,delta_zero] at e

end Gauge
end Wind

end
end Oct.Lattice
