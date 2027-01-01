import OctFinal
import OctLatticeNorm
import OctBottle
/-! A sharp bare-cross bound including a linear stability estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Collapse
open Oct.Lattice
open Oct.MST

variable {M x a b c : ℝ}

/-- The two candidate connections. X is shortest, C is its opposite,
and A,B are the remaining arms in nondecreasing order. -/
structure CrossBound (M x a b c : ℝ) : Prop where
  positive : 0<x
  near : x≤a
  far : a≤b
  opposite : x≤c
  radial : M ≤ a+b+2*q*x+min (x+c) (max c a + q*min c a)

def residual (x a b c : ℝ) : ℝ :=
  let D := a-(2-q)*x
  q*((b-a)+(c-x)) + max (2*q*D) (3*(q-1)*D)

namespace CrossBound
variable (h : CrossBound M x a b c)
include h

theorem stable :
    residual x a b c ≤ 3*(x+a+b+c)-(4-r)*M := by
  have l : M≤a+b+2*q*x+(x+c) :=
    h.radial.trans (add_le_add_right (min_le_left _ _) _)
  have u : M≤a+b+2*q*x+(a+q*x+(c-x)) := by
    apply h.radial.trans
    apply add_le_add_right
    apply (min_le_right _ _).trans
    rcases le_total c a with e|e
    · rw [max_eq_right e,min_eq_left e]
      nlinarith [h.opposite,q_lt]
    · rw [max_eq_left e,min_eq_right e]
      nlinarith [h.near,q_lt]
  have p : 0≤4-r := by linarith [r_hi]
  unfold residual
  rw [add_max]
  apply max_le
  · have h' := mul_le_mul_of_nonneg_left l p
    unfold q at *
    linarith
  · have h' := mul_le_mul_of_nonneg_left u p
    unfold q at *
    linarith

theorem residual_pos : 0≤residual x a b c := by
  have p : 0≤q*((b-a)+(c-x)) :=
    mul_nonneg q_nn (add_nonneg (sub_nonneg.mpr h.far) (sub_nonneg.mpr h.opposite))
  unfold residual
  apply add_nonneg p
  rcases le_total 0 (a-(2-q)*x) with k|k
  · exact le_max_of_le_left (mul_nonneg (by linarith [q_nn]) k)
  · exact le_max_of_le_right (mul_nonneg_of_nonpos_of_nonpos (by linarith [q_lt]) k)

theorem sharp : (4-r)*M≤3*(x+a+b+c) := by
  linarith [h.stable,h.residual_pos]

theorem equality :
    (4-r)*M=3*(x+a+b+c) ↔ c=x ∧ a=b ∧ a=(2-q)*x ∧ M=6*x := by
  constructor
  · intro eq
    have st := h.stable
    rw [←eq,sub_self] at st
    have p := mul_nonneg q_nn (show 0≤(b-a)+(c-x) by linarith [h.far,h.opposite])
    unfold residual at st
    have a' : a=(2-q)*x := by
      rcases lt_trichotomy a ((2-q)*x) with lt|eq'|gt
      · have w := mul_pos_of_neg_of_neg (show 3*(q-1)<0 by linarith [q_lt]) (sub_neg.mpr lt)
        linarith [le_max_right (2*q*(a-(2-q)*x)) (3*(q-1)*(a-(2-q)*x))]
      · exact eq'
      · have w := mul_pos (show 0<2*q by linarith [q_pos]) (sub_pos.mpr gt)
        linarith [le_max_left (2*q*(a-(2-q)*x)) (3*(q-1)*(a-(2-q)*x))]
    have same : (b-a)+(c-x)=0 := by
      have z : a-(2-q)*x=0 := sub_eq_zero.mpr a'
      simp only [z,mul_zero,max_self,add_zero] at st
      exact (mul_eq_zero.mp (le_antisymm st p)).resolve_left q_pos.ne'
    have c' : c=x := by linarith [h.far,h.opposite]
    have b' : a=b := by linarith
    refine ⟨c',b',a',?_⟩
    rw [c',←b',a'] at eq
    apply mul_left_cancel₀ (by linarith [r_hi] : 4-r≠0)
    rw [eq];unfold q;ring
  · rintro ⟨hc,hb,ha,hm⟩
    rw [hc,←hb,ha,hm];unfold q;ring

theorem strict : Oct.alpha*M < x+a+b+c := by
  have pos : 0<x+a+b+c := by linarith [h.positive,h.near,h.far,h.opposite]
  rcases le_or_gt M 0 with d|d
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos Oct.alpha_pos.le d) pos
  · have p : 3*Oct.alpha<4-r := by unfold Oct.alpha;linarith [r_hi]
    linarith [mul_lt_mul_of_pos_right p d,h.sharp]
end CrossBound

variable {ι : Type*} {B : ι → ι → ℝ}
  {X A T C : ι}

/-- The ultrametric is computed on all labels first. The four marks
need not exhaust the set used for bottleneck paths. -/
theorem by_edges [DecidableEq ι] (hB : Ultra B)
    (xp : 0<x) (xa : x≤a) (ab : a≤b) (xc : x≤c)
    (ax : B A X ≤ a+q*x) (bx : B T X ≤ b+q*x) (cx : B C X ≤ x+c)
    (ca : B C A ≤ max c a + q*min c a) :
    CrossBound (mass B {C,T,A,X}) x a b c := by
  refine ⟨xp,xa,ab,xc,?_⟩
  rw [mass_insert hB,mass_insert hB,mass_pair hB]
  have t := (fee_le B (s:={A,X}) (y:=X) (by simp) T).trans bx
  have h : fee B {T,A,X} C ≤ min (x+c) (max c a + q*min c a) :=
    le_min ((fee_le B (y:=X) (by simp) C).trans cx) ((fee_le B (y:=A) (by simp) C).trans ca)
  linarith

def adjacentLength (p l : ℝ) := max p l + q*min p l

theorem adjacentLength_bounds {p l : ℝ} (hp : 0≤p) (hl : 0≤l) :
    max p l ≤ adjacentLength p l := le_add_of_nonneg_right (mul_nonneg q_nn (le_min hp hl))

/-- Either the full triangle lifts, or the two radial-to-base paths
lead to an intermediate label on a base at a smaller scale. -/
inductive Radial (d : ι → ι → ℝ) (i j : ι) (p l D : ℝ) : Prop where
  | full (edge : d i j ≤ D)
  | stop (z : ι) (s u v : ℝ) (pos : 0<s) (short : s<1)
      (left : 0≤u) (right : 0≤v) (sum : u+v=s*D)
      (path₁ : d i z≤(1-s)*p+u) (path₂ : d z j≤(1-s)*l+v)

variable {d : ι → ι → ℝ} {i j : ι} {p l D : ℝ}

theorem Radial.estimate (rad : Radial d i j p l D) (hp : 0≤p) (_hl : 0≤l) (hD : 0≤D) :
    ∃ s, 0<s ∧ s≤1 ∧ (s=1 → d i j ≤ D) ∧
      bottle d i j ≤ (1-s)*max p l + s*D := by
  cases rad with
  | full h =>
    exact ⟨1,zero_lt_one,le_rfl,fun _ => h,
      by simpa using (bottle_le hD (.single h))⟩
  | stop z s a b hs hh ha hb eq f g =>
    have z1 := mul_nonneg (sub_nonneg.mpr hh.le) (show 0≤max p l from le_max_of_le_left hp)
    have z2 := mul_nonneg hs.le hD
    refine ⟨s,hs,hh.le,by intro h;exact False.elim (hh.ne h),
      bottle_le (add_nonneg z1 z2) (.tail (.single (show d i z ≤ _ from ?_)) ?_)⟩
    · linarith [mul_le_mul_of_nonneg_left (le_max_left p l) (sub_nonneg.mpr hh.le)]
    · linarith [mul_le_mul_of_nonneg_left (le_max_right p l) (sub_nonneg.mpr hh.le)]

theorem Radial.le (rad : Radial d i j p l D) (hp : 0≤p) (hl : 0≤l) (hD : 0≤D) :
    bottle d i j ≤ max (max p l) D := by
  obtain ⟨s,hs,hh,_,eq⟩ := rad.estimate hp hl hD
  linarith [mul_le_mul_of_nonneg_left (le_max_left (max p l) D) (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_left (le_max_right (max p l) D) hs.le]

theorem Radial.strict (rad : Radial d i j p l D) (hp : 0≤p) (hl : 0≤l) (hD : 0≤D)
    (lt : D<max p l) : bottle d i j < max p l := by
  obtain ⟨s,hs,_,_,eq⟩ := rad.estimate hp hl hD
  linarith [mul_lt_mul_of_pos_left lt hs]

theorem Radial.bound (rad : Radial d i j p l (adjacentLength p l)) (hp : 0≤p) (hl : 0≤l) :
    bottle d i j ≤ adjacentLength p l := by
  have e := adjacentLength_bounds hp hl
  simpa only [max_eq_right e] using rad.le hp hl ((le_max_of_le_left hp).trans e)

theorem Radial.rigid (rad : Radial d i j p l D) (hp : 0≤p) (hl : 0≤l)
    (large : max p l<D) (eq : bottle d i j=D) : d i j=D := by
  have hD : 0≤D := le_trans (le_max_of_le_left hp) large.le
  obtain ⟨s,hs,hh,full,cost⟩ := rad.estimate hp hl hD
  have exacts : s=1 := by
    by_contra h
    have z := mul_lt_mul_of_pos_left large (sub_pos.mpr (lt_of_le_of_ne hh h))
    linarith
  apply le_antisymm (full exacts)
  by_contra! hd
  have w := bottle_le (show 0≤max 0 (d i j) by simp) (.single (show d i j ≤ max 0 (d i j) by simp))
  exact not_le.mpr (max_lt ((le_max_of_le_left hp).trans_lt large) hd) (eq ▸ w)

theorem radial_cross [DecidableEq ι] (sym : ∀ x y, d x y=d y x)
    (xp : 0<x) (xa : x≤a) (ab : a≤b) (xc : x≤c)
    (ax : Radial d A X a x (adjacentLength a x))
    (bx : Radial d T X b x (adjacentLength b x))
    (cx : d C X ≤ x+c)
    (ca : Radial d C A c a (adjacentLength c a)) :
    CrossBound (mass (bottle d) {C,T,A,X}) x a b c := by
  have xb := xa.trans ab
  refine by_edges (bottle_ultra sym) xp xa ab xc ?_ ?_ ?_ ?_
  · simpa [adjacentLength,max_eq_left xa,min_eq_right xa] using ax.bound (xp.le.trans xa) xp.le
  · simpa [adjacentLength,max_eq_left xb,min_eq_right xb] using bx.bound (xp.le.trans xb) xp.le
  · exact bottle_le (by linarith) (.single cx)
  · exact ca.bound (xp.le.trans xc) (xp.le.trans xa)

end Oct.Bridge.Collapse
