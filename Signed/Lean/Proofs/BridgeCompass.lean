import OctLatticeEntry
/-! A shortest route in the octagonal norm along a compass direction is straight, even across panels. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked

private theorem straight_east {x y : ℝ × ℝ} {a b l : ℝ}
    (hx : N x ≤ a) (hy : N y ≤ b) (price : a+b ≤ l)
    (whole : x+y=l • ((1,0) : ℝ × ℝ)) :
    x=a • ((1,0) : ℝ × ℝ) := by
  have xx : x.1 + y.1 = l := by simpa using congrArg Prod.fst whole
  have xle := (le_abs_self _).trans ((fst_le_N x).trans hx)
  have yle := (le_abs_self _).trans ((fst_le_N y).trans hy)
  have xeq : x.1=a := by linarith only [price,xx,xle,yle]
  have ly : q*|x.2| ≤ 0 := by
    linarith only [(N_major_x x).trans hx,le_abs_self x.1,xeq]
  have y0 : x.2=0 := by
    by_contra ne
    exact not_lt_of_ge ly (mul_pos q_pos (abs_pos.mpr ne))
  ext <;> simp [xeq,y0]

theorem compass_fraction {x y w : ℝ × ℝ} {a b l : ℝ} {d : ℕ}
    (hd : d < 8) (hw : w = compass d)
    (hx : N x ≤ a) (hy : N y ≤ b) (price : a+b ≤ l)
    (whole : x+y=l • w) : x=a • w := by
  have east : Oct.Lattice.spin d w = (1,0) := by
    rw [hw,spin_compass hd hd,show (d+8-d)%8=0 by omega];rfl
  have xx : N (Oct.Lattice.spin d x) ≤ a := by rw [N_spin];exact hx
  have yy : N (Oct.Lattice.spin d y) ≤ b := by rw [N_spin];exact hy
  have h := straight_east xx yy price (by rw [←spin_add,whole,spin_smul,east])
  apply sub_eq_zero.mp
  apply (N_eq_zero_iff _).mp
  rw [←N_spin d,spin_sub,h,spin_smul,east,sub_self,N_zero]

variable {W : Type} [DecidableEq W] {D : Complex W} {p : W → Plane}
variable {x y : Point D} {w : ℝ × ℝ} {d : ℕ} {l c : ℝ}

theorem compass_entry (hd : d < 8) (hw : w=compass d)
    (pos : Positive D p) {fs : List (Face D)}
    (route : Route (panel D) (develop D p) x y fs c)
    (price : c ≤ l) (hl : 0 < l)
    (whole : (develop D p y).pt - (develop D p x).pt = l • w) :
    ∃ (f : Face D) (z : Point D) (a : ℝ), x ∈ panel D f ∧ z ∈ panel D f ∧ 0 < a ∧
      (develop D p z).pt - (develop D p x).pt = a • w := by
  induction route with
  | nil x =>
    rw [sub_self] at whole
    have ne : compass d ≠ 0 := by
      have z : Oct.Lattice.spin d (compass d)=(1,0) := by
        rw [spin_compass hd hd,show (d+8-d)%8=0 by omega];rfl
      intro eq
      rw [eq,show Oct.Lattice.spin d 0=0 by
        rw [←N_eq_zero_iff,N_spin,N_zero]] at z
      exact zero_ne_one (congrArg Prod.fst z)
    exact (ne (hw ▸ (smul_eq_zero.mp whole.symm).resolve_left hl.ne')).elim
  | @step x z y l' c' i hx hz tail ih =>
    by_cases zero : dist (develop D p x) (develop D p z) = 0
    · have eq := pos i i (Or.inl rfl) x hx z hz (dist_eq_zero.mp zero)
      subst z
      rw [dist_self,zero_add] at price
      exact ih price whole
    · refine ⟨i,z,_,hx,hz,lt_of_le_of_ne dist_nonneg (Ne.symm zero),?_⟩
      have left : N ((develop D p z).pt - (develop D p x).pt) ≤
          dist (develop D p x) (develop D p z) := by rw [dist_comm];exact le_rfl
      have right : N ((develop D p y).pt - (develop D p z).pt) ≤ c' := by
        rw [N_sub_comm]
        exact tail.chord
      exact compass_fraction hd hw left right price (by rw [add_comm,sub_add_sub_cancel,whole])

theorem compass_starts {i : Label D} (g : Polygon D) (pos : Positive D p)
    (hd : d < 8) (hw : w=compass d) (hl : 0 < l)
    (distance : pathDist D p (asPoint D i) y ≤ l)
    (straight : (develop D p y).pt - (p i.val).pt = l • w) :
    Starts D p i (l • w) := by
  obtain ⟨fs,_,route⟩ := g.attained p (asPoint D i) y
  obtain ⟨f,z,a,hx,hz,ha,eq⟩ := compass_entry hd hw pos route distance hl
    (by rw [develop_vertex,straight])
  have mem : i.val ∈ f.val := by
    by_contra ne
    have e := hx.2.1 _ ne
    simp [asPoint,dirac] at e
  refine ⟨f,z,a/l,mem,hz,div_pos ha hl,?_⟩
  rw [develop_vertex] at eq
  rw [eq,smul_smul,div_mul_cancel₀ _ hl.ne']

end Oct.Bridge.Rooted
