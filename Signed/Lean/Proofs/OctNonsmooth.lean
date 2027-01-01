import OctJunction
import OctLatticeCompass
import OctLatticeNormalize
import MotionDirections

/-! The nonsmooth limit. In the polar octagon no two points of
a single supporting face can differ by a polar unit vector. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Select
open Oct.Lattice
local notation "V" => (ℝ × ℝ)
variable {x y z f g h : V} {T : V → V}

theorem moved_dot (ht : Move T) (x y : V) : dot (T x) (T y) = dot x y := by
  induction ht with
  | base => rfl
  | rot _ ih => exact (cw_dot _ _).trans ih
  | ref _ ih =>
    simp only [mirror,dot, neg_mul_neg] at *
    rw [add_comm]; exact ih

theorem onto (ht : Move T) : Function.Surjective T := by
  induction ht with
  | base => exact fun z => ⟨z,rfl⟩
  | ref _ ih =>
    intro z
    obtain ⟨y,hy⟩ := ih (mirror z)
    exact ⟨y,by simp only [hy,mirror_mirror]⟩
  | rot _ ih =>
    intro z
    obtain ⟨y,hy⟩ := ih (spin 7 z)
    refine ⟨y,?_⟩
    simp only [hy]
    exact spin_eight z

theorem moved_polar (ht : Move T) (hf : Polar f) : Polar (T f) := by
  intro u
  obtain ⟨v,rfl⟩ := onto ht u
  rw [moved_dot ht, ht.norm]
  exact hf v

structure Unit (x f : V) : Prop where
  unit : N x = 1
  bounded : Polar f
  value : dot f x = 1

theorem Unit.moves (hx : Unit x f) (ht : Move T) : Unit (T x) (T f) :=
  ⟨(ht.norm _).trans hx.unit, moved_polar ht hx.bounded, (moved_dot ht _ _).trans hx.value⟩

theorem Unit.neg (hx : Unit x f) : Unit (-x) (-f) := hx.moves neg_move

theorem Unit.bounds (hx : Unit x f) (hy : N y = 1) :
    -1 ≤ dot f y ∧ dot f y ≤ 1 := by
  have h := hx.neg.bounded y
  have e : dot (-f) y = -dot f y := by simp [dot];ring
  rw [e,hy] at h
  exact ⟨by linarith, (hx.bounded y).trans_eq hy⟩

theorem side_anchor {p : ℝ} (hp : 0 ≤ p ∧ p ≤ r/4) (hf : Unit (A p) f) :
    f.1 = 1 ∧ |f.2| ≤ q ∧ (0 < p → f.2 = q) := by
  obtain ⟨hf₁,_,hf₂⟩ := polar_iff.mp hf.bounded
  have ev := hf.value
  simp only [A,dot] at ev
  have hold := (le_abs_self _).trans hf₁
  have sum : f.1+f.2 ≤ 1+q := by linarith [le_abs_self f.1,le_abs_self f.2]
  have pos : 0 < 1-(1+q)*p := by
    rw [one_add_q]
    nlinarith [hp.2,r_nn,r_sq]
  have h₁ : f.1 = 1 := by
    by_contra hn
    have h := mul_pos (sub_pos.mpr (lt_of_le_of_ne hold hn)) pos
    have ht := mul_nonneg hp.1 (sub_nonneg.mpr sum)
    linarith
  refine ⟨h₁,by linarith [le_abs_self f.1],?_⟩
  intro hh
  rw [h₁] at ev
  apply mul_right_cancel₀ hh.ne'
  linarith

theorem face_width (h₁ : Unit x f) (h₂ : Unit x g) (hy : N y=1) :
    dot (f-g) y < 1 := by
  obtain ⟨p,T,hp,ht,hT⟩ := normalize_vector h₁.unit
  have e := h₁.moves ht
  have w := h₂.moves ht
  rw [hT] at e w
  obtain ⟨a,b,_⟩ := side_anchor hp e
  obtain ⟨c,d,_⟩ := side_anchor hp w
  rw [← moved_dot ht, ht.sub]
  have ly : |(T y).2| ≤ 1 := (snd_le_N _).trans_eq ((ht.norm _).trans hy)
  simp only [dot, Prod.fst_sub,Prod.snd_sub,a,c,sub_self,zero_mul,zero_add]
  have ub : |(T f).2 - (T g).2| ≤ 2*q := by
    linarith [abs_sub (T f).2 (T g).2]
  apply lt_of_le_of_lt (le_abs_self _)
  rw [abs_mul]
  have hmul := mul_le_mul ub ly (abs_nonneg _) (by linarith [q_nn])
  exact hmul.trans_lt (by unfold q; linarith [r_hi])

theorem eval_add (a b c : V) : dot (a+b) c = dot a c + dot b c := Pressure.dot_add _ _ _

theorem strict (hf : Unit x f) (hg : Unit y g) (hh : Unit z h) (hey : f+g+h=0) :
    dot f y < 0 := by
  by_contra! hn
  have hval : dot f y + dot g y + dot h y = 0 := by
    rw [←eval_add,←eval_add,hey]
    simp [dot]
  have hb := (hh.bounds hg.unit).1
  rw [hg.value] at hval
  have hv : dot h y = -1 := by linarith
  have hc : Unit y (-h) := ⟨hg.unit,hh.neg.bounded,by
    have hw : dot (-h) y = -dot h y := Pressure.dot_neg _ _
    rw [hw,hv,neg_neg]⟩
  have hot := face_width hc hg hf.unit
  have hid : -h - g = f := by
    rw [sub_eq_iff_eq_add]
    exact (eq_neg_of_add_eq_zero_left hey).symm
  rw [hid,hf.value] at hot
  exact lt_irrefl _ hot

end Oct.Select
