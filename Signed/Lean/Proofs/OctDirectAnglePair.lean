import OctNonsmooth

/-! A feasible pair of unit supports forces at least a Euclidean right angle. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Lattice
local notation "V" => (ℝ × ℝ)
variable {x y f g : V} {p : ℝ} {T : V → V}

def Compatible (x y : V) : Prop :=
  ∃ f g, Select.Unit x f ∧ Select.Unit y g ∧ Polar (f+g)

theorem Compatible.symm (h : Compatible x y) : Compatible y x := by
  obtain ⟨f,g,a,b,c⟩ := h
  exact ⟨g,f,b,a,by rwa [add_comm]⟩

theorem Compatible.unit (h : Compatible x y) : N x = 1 := by
  obtain ⟨_,_,a,_,_⟩ := h
  exact a.unit

theorem Compatible.map (h : Compatible x y) (m : Move T) : Compatible (T x) (T y) := by
  obtain ⟨f,g,a,b,c⟩ := h
  exact ⟨_,_,a.moves m,b.moves m,by
    have k : T 0 = 0 := by simpa using m.sub 0 0
    have l : T (-g) = -T g := by rw [← zero_sub,m.sub,k,zero_sub]
    have v := Select.moved_polar m c
    rw [← sub_neg_eq_add,m.sub,l,sub_neg_eq_add] at v; exact v⟩

private theorem chart (hp : 0 ≤ p ∧ p ≤ r/4) (h : Compatible (A p) y) :
    y.1 ≤ 0 ∧ dot (A p) y ≤ 0 ∧ (dot (A p) y = 0 → p = 0) := by
  obtain ⟨f,g,hf,hg,pol⟩ := h
  obtain ⟨a,_,b⟩ := Select.side_anchor hp hf
  obtain ⟨gx,gy,gs⟩ := polar_iff.mp hg.bounded
  obtain ⟨cx,cy,_⟩ := polar_iff.mp pol
  simp only [Prod.fst_add,Prod.snd_add,a] at cx cy
  have neg : g.1 ≤ 0 := by linarith only [le_abs_self (1+g.1),cx]
  have val := hg.value
  unfold dot at val
  have bound := N_major_y y
  rw [hg.unit] at bound
  have cap : g.2*y.2 ≤ |y.2| := by
    exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) gy)
  have left : y.1 ≤ 0 := by
    by_contra! pos
    linarith only [mul_nonpos_of_nonpos_of_nonneg neg pos.le,val,cap,bound,mul_pos q_pos (abs_pos.mpr pos.ne')]
  refine ⟨left,?_⟩
  rcases eq_or_lt_of_le hp.1 with z|pos
  · subst p
    simpa [A,dot] using left
  have top : g.2 < 1 := by
    rw [b pos] at cy
    linarith [le_abs_self (q+g.2),q_pos]
  have small : y.2 ≤ -y.1 := by
    by_contra! bad
    have pp : 0 < y.2 := by linarith
    have lower := N_major_y y
    rw [hg.unit,abs_of_nonpos left,abs_of_pos pp] at lower
    have sum : -g.1+g.2 ≤ 1+q := by linarith [neg_le_abs g.1,le_abs_self g.2]
    linarith only [lower,val,mul_lt_mul_of_pos_right top (sub_pos.mpr bad),
      mul_le_mul_of_nonneg_right sum (neg_nonneg.mpr left)]
  have large : p < 1-q*p := by
    rw [lt_sub_iff_add_lt,← one_add_mul,one_add_q]
    nlinarith only [hp.2,r_nn,r_sq]
  have obt : dot (A p) y < 0 := by
    simp only [A,dot]
    rcases lt_or_eq_of_le left with negx|z
    · linarith only [mul_lt_mul_of_neg_right large negx,mul_le_mul_of_nonneg_left small pos.le]
    have ny : y.2 ≠ 0 := by
      intro hy
      have h0 : y = 0 := Prod.ext z hy
      have v := hg.unit
      rw [h0,N_zero] at v
      norm_num at v
    rw [z,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg pos (lt_of_le_of_ne (by linarith) ny)
  exact ⟨obt.le,fun e => (obt.ne e).elim⟩

theorem chart_left (hp : 0 ≤ p ∧ p ≤ r/4) (h : Compatible (A p) y) : y.1 ≤ 0 :=
  (chart hp h).1

theorem Compatible.dot_le (h : Compatible x y) : dot x y ≤ 0 := by
  obtain ⟨p,T,hp,m,e⟩ := normalize_vector h.unit
  have b := h.map m
  rw [e] at b
  rw [← Select.moved_dot m,e]
  exact (chart hp b).2.1

theorem dot_nonpos (hx : Select.Unit x f) (hy : Select.Unit y g) (pol : Polar (f+g)) :
    dot x y ≤ 0 := Compatible.dot_le ⟨f,g,hx,hy,pol⟩

theorem vertical_of_unit (n : N y = 1) (z : y.1 = 0) : y = (0,1) ∨ y = (0,-1) := by
  have k : |y.2| = 1 := by simpa [N,z] using n
  rcases eq_or_eq_neg_of_abs_eq k with f|f
  · exact .inl (Prod.ext z f)
  exact .inr (Prod.ext z f)

theorem Compatible.right_angle (h : Compatible x y) (eq : dot x y = 0) :
    ∃ T : V → V, Move T ∧ T x = (1,0) ∧ T y = (0,1) := by
  obtain ⟨p,T,hp,m,e⟩ := normalize_vector h.unit
  have b := h.map m
  rw [← Select.moved_dot m,e] at eq
  rw [e] at b
  have z := (chart hp b).2.2 eq
  subst p
  have east : T x = (1,0) := by simpa [A] using e
  simp only [A,dot,mul_zero,sub_zero,one_mul,zero_mul,add_zero] at eq
  rcases vertical_of_unit b.symm.unit eq with v|v
  · exact ⟨T,m,east,v⟩
  exact ⟨_,flipY_move.comp m,by simp [east],by simp [v]⟩

theorem right_angle (hx : Select.Unit x f) (hy : Select.Unit y g) (pol : Polar (f+g))
    (eq : dot x y = 0) : ∃ T : V → V, Move T ∧ T x = (1,0) ∧ T y = (0,1) :=
  Compatible.right_angle ⟨f,g,hx,hy,pol⟩ eq

end Oct.Direct
