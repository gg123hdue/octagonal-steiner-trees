import OctLatticeFace

/-!
Integer crossings of the horizontal axis for an oriented Euclidean turn.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

namespace Wind

open Classical
abbrev Vec := ℝ × ℝ

def upper (x : Vec) : Prop := 0 < x.2 ∨ (x.2 = 0 ∧ 0 < x.1)
def flip (x y : Vec) : ℤ := if upper x ↔ upper y then 0 else 1
def sgn (s : ℝ) : ℤ := if 0 < s then 1 else if s < 0 then -1 else 0
def count (x y : Vec) : ℤ := flip x y * sgn (det x y)

variable {t x y z : Vec}

theorem upper_neg (h : x ≠ 0) : upper (-x) ↔ ¬upper x := by
  simp only [upper,Prod.fst_neg,Prod.snd_neg]
  constructor
  · intro hn hp
    rcases hn with hx|⟨_,_⟩ <;> rcases hp with hy|⟨_,_⟩ <;> linarith
  intro hn
  by_cases hx : x.2 < 0
  · exact Or.inl (by linarith)
  have he := le_antisymm (le_of_not_gt (fun a => hn (.inl a))) (le_of_not_gt hx)
  have he' : x.1 ≠ 0 := fun a => h (Prod.ext a he)
  exact Or.inr ⟨by linarith,neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (fun b => hn (.inr ⟨he,b⟩))) he')⟩

theorem det_neg (x y : Vec) : det (-x) (-y) = det x y := by simp [det]
theorem det_rev (x y : Vec) : det y x = -det x y := by unfold det; ring

theorem nonzero (h : 0 < det x y) : x ≠ 0 ∧ y ≠ 0 := by
  constructor <;> intro e <;> simp [e,det] at h

theorem antisymm (x y : Vec) : count y x = -count x y := by
  have e : flip y x = flip x y := by simp only [flip,iff_comm]
  rw [count,count,e,det_rev x y,show sgn (-det x y) = -sgn (det x y) by
    unfold sgn; split_ifs <;> norm_num <;> linarith]
  ring

theorem both_neg (x y : Vec) : count (-x) (-y) = count x y := by
  by_cases hx : x = 0
  · simp [hx,count,sgn,det]
  by_cases hy : y = 0
  · simp [hy,count,sgn,det]
  by_cases a : upper x <;> by_cases b : upper y <;>
    simp [count,flip,det_neg,upper_neg hx,upper_neg hy,a,b]

theorem count_pos (h : 0 < det x y) : count x y = flip x y := by
  simp [count,sgn,h]

theorem count_opposite (h : 0 < det x y) : count (-x) y = count x y - 1 := by
  have he : det (-x) y = -det x y := by simp [det]; ring
  rw [count_pos h,count,he,show sgn (-det x y) = -1 by simp [sgn,h,h.le]]
  unfold flip
  rw [upper_neg (nonzero h).1]
  by_cases a : upper x <;> by_cases b : upper y <;> simp [a,b]

theorem positive_impossible (a : upper x) (b : upper y) (c : upper z)
    (h : 0 < det x y) (k : 0 < det y z) (m : 0 ≤ det z x) : False := by
  have aa : 0 ≤ x.2 := by unfold upper at a; rcases a with a|⟨a,_⟩ <;> linarith
  have bb : 0 ≤ y.2 := by unfold upper at b; rcases b with b|⟨b,_⟩ <;> linarith
  have cc : 0 ≤ z.2 := by unfold upper at c; rcases c with c|⟨c,_⟩ <;> linarith
  have e : det x y * z.2 + det y z * x.2 + det z x * y.2 = 0 := by unfold det; ring
  have d : det x y * z.1 + det y z * x.1 + det z x * y.1 = 0 := by unfold det; ring
  have hm := mul_nonneg m bb
  have hx := mul_nonneg k.le aa
  have hz := mul_nonneg h.le cc
  have zx : x.2 = 0 := by
    by_contra hn
    have := mul_pos k (lt_of_le_of_ne aa (Ne.symm hn))
    linarith
  have zz : z.2 = 0 := by
    by_contra hn
    have := mul_pos h (lt_of_le_of_ne cc (Ne.symm hn))
    linarith
  have zm : det z x = 0 := by simp [det,zx,zz]
  have gx := (a.resolve_left (by linarith)).2
  have gz := (c.resolve_left (by linarith)).2
  rw [zm] at d
  linarith only [mul_pos k gx,mul_pos h gz,d]

theorem same_impossible (a : upper x ↔ upper y) (b : upper x ↔ upper z)
    (h : 0 < det x y) (k : 0 < det y z) (m : 0 ≤ det z x) : False := by
  by_cases hx : upper x
  · exact positive_impossible hx (a.mp hx) (b.mp hx) h k m
  exact positive_impossible ((upper_neg (nonzero h).1).mpr hx)
    ((upper_neg (nonzero h).2).mpr (mt a.mpr hx))
    ((upper_neg (nonzero k).2).mpr (mt b.mpr hx))
    (by rwa [det_neg]) (by rwa [det_neg]) (by rwa [det_neg])

theorem face_order (h : 0 < det t x) (k : 0 < det t y)
    (a : upper t ↔ upper x) (b : ¬(upper t ↔ upper y)) : 0 < det x y := by
  by_contra! hn
  have g : upper (-y) ↔ upper t := by
    rw [upper_neg (nonzero k).2]
    by_cases ht : upper t <;> by_cases hy : upper y <;> simp [ht,hy] at b ⊢
  exact same_impossible g (g.trans a) (by
    have e : det (-y) t = det t y := by simp [det]; ring
    rwa [e]) h (by
    have e : det x (-y) = -det x y := by simp [det]; ring
    rw [e]; linarith)

theorem semicircle (h : 0 < det t x) (k : 0 < det t y) :
    count x y = count t y - count t x := by
  rw [count_pos h,count_pos k]
  by_cases a : upper t ↔ upper x <;> by_cases b : upper t ↔ upper y
  · have e := a.symm.trans b
    simp only [count,flip,ite_eq_left a,ite_eq_left b,ite_eq_left e,zero_mul,sub_zero]
  · have n : ¬(upper x ↔ upper y) := fun g => b (a.trans g)
    rw [count_pos (face_order h k a b)]
    simp only [flip,ite_eq_left a,ite_eq_right b,ite_eq_right n,sub_zero]
  · have n : ¬(upper y ↔ upper x) := fun g => a (b.trans g)
    rw [antisymm y x,count_pos (face_order k h b a)]
    simp only [flip,ite_eq_left b,ite_eq_right a,ite_eq_right n,zero_sub]
  · have e : upper x ↔ upper y := by
      by_cases ht : upper t <;> by_cases hx : upper x <;> by_cases hy : upper y <;>
        simp [ht,hx,hy] at a b ⊢
    simp only [count,flip,ite_eq_right a,ite_eq_right b,ite_eq_left e,sub_self,zero_mul]

theorem circle (h : 0 < det x y) (k : 0 < det y z) (m : 0 < det z x) :
    count x y + count y z + count z x = 2 := by
  have e := fun a b => same_impossible a b h k m.le
  rw [count_pos h,count_pos k,count_pos m]
  by_cases a : upper x <;> by_cases b : upper y <;> by_cases c : upper z <;>
    simp [flip,a,b,c] at e ⊢

theorem in_half (a : 0 < det t x) (b : 0 < det t y) (c : 0 < det t z) :
    count x y + count y z = count x z := by
  rw [semicircle a b,semicircle b c,semicircle a c]
  ring

end Wind

end
end Oct.Lattice
