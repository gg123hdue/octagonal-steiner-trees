import OctLatticeSecants
import OctLatticeBearing

/-!
Euclidean bearings decompose into a residue modulo a half-turn and the integer crossing cocycle.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

namespace Wind

open Real
variable {x y : Vec} {a b : ℝ}

theorem ahead (h : Bearing x a) : Bearing (-x) (a+4) := by
  obtain ⟨l,hl,hx,hy⟩ := h
  refine ⟨l,hl,?_,?_⟩ <;>
    rw [show (a+4)*(π/4) = a*(π/4)+π by ring] <;>
    simp [hx,hy,cos_add_pi,sin_add_pi]

theorem behind (h : Bearing x a) : Bearing (-x) (a-4) := by
  obtain ⟨l,hl,hx,hy⟩ := h
  refine ⟨l,hl,?_,?_⟩ <;>
    rw [show (a-4)*(π/4) = a*(π/4)-π by ring] <;>
    simp [hx,hy,cos_sub_pi,sin_sub_pi]

theorem positive_sine {a : ℝ} (ha : 0 < a) (hb : a < 4) : 0 < sin (a*(π/4)) :=
  sin_pos_of_pos_of_lt_pi (by have := pi_pos; positivity)
    (by nlinarith [mul_pos (sub_pos.mpr hb) pi_pos])

theorem bearing_pos (hx : Bearing x a) (hy : Bearing y b)
    (lt : a < b) (h : b < a+4) : 0 < det x y := by
  obtain ⟨l,hl,ex,ey⟩ := hx
  obtain ⟨m,hm,fx,fy⟩ := hy
  have e : det x y = l*m*sin ((b-a)*(π/4)) := by
    unfold det
    rw [ex,ey,fx,fy,sub_mul,sin_sub]
    ring
  rw [e]
  exact mul_pos (mul_pos hl hm) (positive_sine (by linarith) (by linarith))

theorem bearing_upper (h : Bearing x a) (ha : 0 ≤ a) (hb : a < 4) : upper x := by
  obtain ⟨l,hl,ex,ey⟩ := h
  rcases ha.eq_or_lt with e|e
  · subst a
    exact Or.inr ⟨by simp [ey],by simp [ex,hl]⟩
  exact Or.inl (by rw [ey]; exact mul_pos hl (positive_sine e hb))

def Reduced (x : Vec) (a : ℝ) := 0 ≤ a ∧ a < 4 ∧ (Bearing x a ∨ Bearing (-x) a)

open Classical in
def residual (x : Vec) := if h : ∃ a, Reduced x a then Classical.choose h else 0

theorem Reduced.not_lt (a1 : Reduced x a) (a2 : Reduced x b) : ¬a < b := by
  rintro lt
  obtain ⟨lo,_,ha⟩ := a1
  obtain ⟨_,hi,hb⟩ := a2
  rcases ha with e|e <;> rcases hb with f|f <;>
    have u := bearing_pos e f lt (by linarith) <;>
    simp [det] at u <;> linarith

theorem Reduced.eq (a1 : Reduced x a) : residual x = a := by
  have h : ∃ b, Reduced x b := ⟨a,a1⟩
  rw [residual,dite_eq_left h]
  have a2 := Classical.choose_spec h
  exact le_antisymm (le_of_not_gt (a1.not_lt a2)) (le_of_not_gt (a2.not_lt a1))

theorem res_neg (x : Vec) : residual (-x) = residual x := by
  have e : Reduced (-x) = Reduced x := by
    funext a
    simp only [Reduced,neg_neg,or_comm]
  unfold residual
  rw [e]

def delta (x y : Vec) : ℝ := 4 * (count x y : ℝ) + residual y - residual x

theorem delta_rev (x y : Vec) : delta y x = -delta x y := by
  rw [delta,delta,antisymm x y,Int.cast_neg]
  ring

theorem delta_neg (x y : Vec) : delta (-x) (-y) = delta x y := by
  rw [delta,delta,both_neg,res_neg,res_neg]

theorem delta_zero (x : Vec) : delta x x = 0 := by simp [delta,count_self]

theorem basic (hx : Bearing x a) (hy : Bearing y b) (lo : 0 ≤ a) (hi : a < 4)
    (lt : a < b) (h : b < a+4) : delta x y = b-a := by
  have ex := bearing_upper hx lo hi
  have xy := bearing_pos hx hy lt h
  rw [delta,count_pos xy,(show Reduced x a from ⟨lo,hi,.inl hx⟩).eq]
  by_cases g : b < 4
  · have ey := bearing_upper hy (by linarith) g
    rw [(show Reduced y b from ⟨by linarith,g,.inl hy⟩).eq]
    simp [flip,ex,ey]
  have ey := (upper_neg (nonzero xy).2).mp
    (bearing_upper (behind hy) (by linarith) (by linarith))
  rw [(show Reduced y (b-4) from ⟨by linarith,by linarith,.inr (behind hy)⟩).eq]
  simp [flip,ex,ey]


def LiftPair (x y : Vec) (a b : ℝ) :=
  (Bearing x a ∧ Bearing y b) ∨ (Bearing (-x) a ∧ Bearing (-y) b)

theorem LiftPair.sub (h : LiftPair x y a b) : LiftPair x y (a-4) (b-4) := by
  rcases h with ⟨g,k⟩|⟨g,k⟩
  · exact .inr ⟨behind g,behind k⟩
  exact .inl ⟨by simpa using behind g,by simpa using behind k⟩

theorem LiftPair.add (h : LiftPair x y a b) : LiftPair x y (a+4) (b+4) := by
  rcases h with ⟨g,k⟩|⟨g,k⟩
  · exact .inr ⟨ahead g,ahead k⟩
  exact .inl ⟨by simpa using ahead g,by simpa using ahead k⟩

theorem shift_pair (hx : Bearing x a) (hy : Bearing y b) (n : ℤ) :
    LiftPair x y (a-4*n) (b-4*n) := by
  induction n using Int.induction_on with
  | zero => simpa using (show LiftPair x y a b from .inl ⟨hx,hy⟩)
  | succ n ih =>
    convert ih.sub using 1 <;> push_cast <;> ring
  | pred n ih =>
    convert ih.add using 1 <;> push_cast <;> ring

theorem formula (h : Corner x y a) : delta x y = a := by
  obtain ⟨ha,ga,t,hx,hy⟩ := h
  let n := ⌊t/4⌋
  have lo : 0 ≤ t-4*n := by have : (n:ℝ) ≤ t/4 := Int.floor_le _; linarith
  have hi : t-4*n < 4 := by have : t/4 < (n:ℝ)+1 := Int.lt_floor_add_one _; linarith
  rcases shift_pair hx hy n with ⟨A,B⟩|⟨A,B⟩
  · rw [basic A B lo hi (by linarith) (by linarith)]
    ring
  rw [← delta_neg, basic A B lo hi (by linarith) (by linarith)]
  ring

end Wind


end
end Oct.Lattice
