import OctLatticeAngle

/-!
Turning angle of a lifted arc with noncrossing comparison pieces, in any number of turns.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset
namespace Wind

def Along (x y : Vec) := ∃ l : ℝ, 0 < l ∧ x = l • y
variable {x y u v : Vec}

theorem Along.left (h : Along x y) (u : Vec) : count x u = count y u := by
  obtain ⟨l,hl,rfl⟩ := h
  have e : det (l • y) u = l*det y u := by simp [det]; ring
  have t : upper (l • y) ↔ upper y := by
    simp [upper,mul_pos_iff_of_pos_left hl,hl.ne']
  have k : l * det y u < 0 ↔ det y u < 0 := by
    rw [← neg_pos,← mul_neg,mul_pos_iff_of_pos_left hl,neg_pos]
  have z : flip (l • y) u = flip y u := by
    by_cases a : upper y ↔ upper u
    · rw [flip,flip,ite_eq_left (t.trans a),ite_eq_left a]
    have ha : ¬(upper (l • y) ↔ upper u) := fun h => a (t.symm.trans h)
    rw [flip,flip,ite_eq_right ha,ite_eq_right a]
  simp only [count,e,sgn,mul_pos_iff_of_pos_left hl,k,z]

theorem Along.right (h : Along x y) (u : Vec) : count u x = count u y := by
  rw [antisymm x u,antisymm y u,h.left]

theorem Along.neg (h : Along x y) : Along (-x) (-y) := by
  obtain ⟨l,hl,rfl⟩ := h
  exact ⟨l,hl,by rw [smul_neg]⟩

namespace Gauge
variable {V : Type} {D : Complex V} {p q : V → Vec} {G : Gauge D p q}
    {a b u v : Vec} {d : ℤ} {E F : List Edge} {s t w : ℝ} {x y z : Ray V}

/-- This identity uses the noncrossing of the comparison arc, without
an Euler equation, an injective physical development, or a bound on turns. -/
theorem gap (path : Arc a b u v d E F) (visA : Visible a E) (visB : Visible b F)
    (base : G.out z = b-a) (start : Along u (G.out x)) (endpt : Along v (G.out y))
    (turn : G.Accounts x y d (-w)) (first : G.Angle z x s)
    (last : G.Angle y.rev z.rev t) : w = s+t := by
  have e := path.rotation visA visB
  rw [show a-b = -(b-a) by abel,← base,start.right,endpt.neg.left] at e
  unfold Angle Accounts at first last
  rw [out_rev,out_rev,phase_rev,phase_rev] at last
  have h := congrArg (fun k : ℤ => (k:ℝ)) e
  simp only [Int.cast_add,Int.cast_zero] at h
  unfold Accounts at turn
  linarith

def Bend (x y : Vec) (n : ℕ) : Prop :=
  (n = 0 ∧ x = y ∧ x ≠ 0) ∨ Corner y x (n:ℝ)

theorem Bend.delta_eq {x y : Vec} {n : ℕ} (h : Bend x y n) :
    delta x y = -(n:ℝ) := by
  rcases h with ⟨rfl,rfl,_⟩|h
  · simp [delta_zero]
  rw [delta_rev,formula h]

theorem Bend.openTurn {x y : Vec} {n : ℕ} (h : Bend x y n) : OpenTurn x y := by
  rcases h with ⟨_,rfl,ne⟩|⟨lo,hi,j,ey,ex⟩
  · have d : 0 < det (x.2,-x.1) x := by
      by_cases h : x.1 = 0
      · have k : x.2 ≠ 0 := fun g => ne (Prod.ext h g)
        simp [det,h,mul_self_pos.mpr k]
      simp [det]
      nlinarith [sq_nonneg x.2,sq_pos_of_ne_zero h]
    exact ⟨_,d,d⟩
  have hp := bearing_pos ey ex (by linarith) (by linarith)
  exact transverse (by rw [det_rev y x]; exact neg_ne_zero.mpr hp.ne')

theorem scaled_turn {x y : Vec} (h : OpenTurn x y) (hu : Along u x) (hv : Along v y) :
    OpenTurn u v := by
  obtain ⟨t,e,g⟩ := h
  obtain ⟨l,hl,rfl⟩ := hu
  obtain ⟨m,hm,rfl⟩ := hv
  refine ⟨t,?_,?_⟩
  · rw [show det t (l • x) = l*det t x by simp [det];ring]; exact mul_pos hl e
  · rw [show det t (m • y) = m*det t y by simp [det];ring]; exact mul_pos hm g

/-- A piecewise-linear arc has one exact chart per segment. The only
angle inputs are the individual right bends or a straight continuation. -/
inductive Trace (G : Gauge D p q) :
    Vec → Vec → Vec → Ray V → Ray V → ℕ → List Edge → List Edge → Prop
  | tip {a b : Vec} {x : Ray V} (ne : a ≠ b)
      (along : Along (b-a) (G.out x)) : Trace G a b b x x 0 [] []
  | cons {a b c nextPt : Vec} {x y z : Ray V} {m n : ℕ} {E F : List Edge}
      (along : Along (b-a) (G.out x))
      (step : Step D p x.face x.v y.face y.v) (bend : Bend x.v y.v m)
      (tail : Trace G b c nextPt y z n E F)
      (clear : DisjointArc [(a,b)] E) :
      Trace G a c b x z (m+n) ((b,nextPt)::E) ((a,b)::F)

theorem Trace.index {pt : Vec} {n : ℕ} (h : Trace G a b pt x y n E F) :
    ∃ v d, Arc a b (pt-a) v d E F ∧ Along (pt-a) (G.out x) ∧
      Along v (G.out y) ∧ G.Accounts x y d (-(n:ℝ)) := by
  induction h with
  | tip ne along =>
    exact ⟨_,_,.tip _ _ ne,along,along,by simp [Accounts]⟩
  | @cons a b c pt x y z m n E F along step bend tail clear ih =>
    obtain ⟨v,d,arc,left,right,acc⟩ := ih
    have turn := scaled_turn (G.openStep step bend.openTurn) along left
    have path := Arc.cons arc turn clear
    rw [show b+(pt-b)=pt by abel] at path
    have ang : G.Angle x y (-(m:ℝ)) := by rw [← bend.delta_eq]; exact G.single step
    refine ⟨_,_,path,along,right,?_⟩
    rw [along.left,left.right,Nat.cast_add,neg_add]
    exact Accounts.add ang acc

theorem Trace.angles {pt : Vec} {n : ℕ} (h : Trace G a b pt x y n E F)
    (visA : Visible a E) (visB : Visible b F) (base : G.out z = b-a)
    (first : G.Angle z x s) (last : G.Angle y.rev z.rev t) : (n:ℝ) = s+t := by
  obtain ⟨_,_,path,left,right,total⟩ := h.index
  exact gap path visA visB base left right total first last

end Gauge
end Wind

end
end Oct.Lattice
