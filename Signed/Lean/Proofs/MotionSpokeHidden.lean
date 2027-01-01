import MotionSpokeCut

/-! Positive arms of a smooth shortest route supply points on the
link. Two such subsegments meeting at a label cannot be visible if
a linear functional is positive on one and nonnegative on the other. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] {T : Mesh V}
    {z : V} {x y X Y : T.Pt} {p : V → XY} {H : Form}

theorem seed {l : List (Face T.faces)} {c : ℝ}
    (q : Route (panel T.faces) (T.smooth 0 p) x y l c)
    (h : c = T.rho 0 p x y) (hxy : x ≠ y) :
    ∃ (f : Face T.faces) (X : T.Pt), x ∈ panel T.faces f ∧ X ∈ panel T.faces f ∧
      X ≠ x ∧ T.between 0 p x y X := by
  induction q with
  | nil => exact (hxy rfl).elim
  | @step x z y l c f hx hz q ih =>
    have edge : T.rho 0 p x z = dist (T.smooth 0 p x) (T.smooth 0 p z) :=
      T.on_panel 0 p hx hz
    rw [← edge] at h
    have tail : T.rho 0 p z y = c := le_antisymm q.bound (by linarith [T.triangle 0 p x z y])
    by_cases he : x = z
    · subst z
      exact ih tail.symm hxy
    exact ⟨f,z,hx,hz,Ne.symm he,by unfold Mesh.between; rwa [tail]⟩

theorem seed_ray (p : V → XY) (ne : T.atLabel z ≠ y) :
    ∃ (f : Face T.faces) (X : T.Pt), z ∈ f.val ∧ X ∈ panel T.faces f ∧
      X ≠ T.atLabel z ∧ T.between 0 p (T.atLabel z) y X := by
  obtain ⟨_,_,q⟩ := T.rho_attains 0 p (T.atLabel z) y
  obtain ⟨f,X,hf,hx,nz,on_ray⟩ := seed q rfl ne
  exact ⟨f,X,T.pos_mem hf (by simp [Mesh.atLabel,asPoint,dirac]),hx,nz,on_ray⟩

theorem arm_cost {f : Face T.faces} (hz : z ∈ f.val) (hx : X ∈ panel T.faces f)
    {s : ℝ} (hs : 0 < s) (hr : Radial p z X s x) :
    T.rho 0 p x (T.atLabel z) = s * G 0 (vec p z X) := by
  rw [T.on_panel 0 p (hr.1 f hz hx) (show T.atLabel z ∈ panel T.faces f from dirac_mem hz),
    T.at_coords]
  change G 0 (vec p z x) = _
  rw [hr.2,G_smul,abs_of_pos hs]

theorem arm_on {f : Face T.faces} (hz : z ∈ f.val) (hx : X ∈ panel T.faces f)
    {s : ℝ} (hs : 0 < s) (ls : s ≤ 1) (hr : Radial p z X s x) :
    T.between 0 p (T.atLabel z) X x := by
  apply T.on_mix 0 p (show T.atLabel z ∈ panel T.faces f from dirac_mem hz)
    hx (hr.1 f hz hx) hs.le ls
  rw [T.at_coords]
  have h := hr.2
  unfold vec at h
  rw [← sub_add_cancel (T.coords p x) (p z),h]
  unfold mix
  module

theorem noncollinear {u v : XY} (a : 0 < G 0 u) (b : 0 < G 0 (-v))
    (hu : 0 < H u) (hv : 0 ≤ H v) : G 0 (u-v) < G 0 u + G 0 (-v) := by
  rw [sub_eq_add_neg]
  apply lt_of_le_of_ne (G_add_le 0 _ _)
  intro eq
  have bad := congrArg H (strict_equality 0 a b rfl rfl eq)
  rw [map_smul,map_smul,map_neg,smul_eq_mul,smul_eq_mul] at bad
  exact (mul_pos (inv_pos.mpr a) hu).not_ge (bad.trans_le
    (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr b).le (neg_nonpos.mpr hv)))

theorem hide {f g : Face T.faces} (hp : Positive T.faces (Mesh.placement p))
    (zf : z ∈ f.val) (zg : z ∈ g.val) (hx : X ∈ panel T.faces f) (hy : Y ∈ panel T.faces g)
    (nz : Y ≠ T.atLabel z) (hu : 0 < H (vec p z X)) (hv : 0 ≤ H (vec p z Y))
    (on_route : T.between 0 p X Y (T.atLabel z)) : ¬ Visible p z X Y := by
  let S := T.surface 0 p hp
  have nonzero {f : Face T.faces} {W : T.Pt} (h : z ∈ f.val) (hw : W ∈ panel T.faces f)
      (hw' : W ≠ T.atLabel z) : 0 < G 0 (vec p z W) := by
    have pos : 0 < T.rho 0 p W (T.atLabel z) := S.pos hw'
    rwa [T.on_panel 0 p hw (show T.atLabel z ∈ panel T.faces f from dirac_mem h),
      T.at_coords] at pos
  have a := nonzero zf hx (fun e => by simp [e] at hu)
  have b := nonzero zg hy nz
  have eq : G 0 (-vec p z Y) = G 0 (vec p z Y) := by
    unfold vec
    rw [neg_sub,Oct.Rounded.G_sub_comm]
  have strict := noncollinear a (b.trans_eq eq.symm) hu hv
  rw [eq] at strict
  rintro ⟨d,hd,v⟩
  let t := min d 1
  have pt : 0 < t := lt_min hd zero_lt_one
  have ut : t ≤ 1 := min_le_right _ _
  obtain ⟨x,rx⟩ := radial p zf hx pt ut
  obtain ⟨y,ry⟩ := radial p zg hy pt ut
  have bound := v t t pt pt (min_le_left _ _) (min_le_left _ _) x y rx ry
  have ax := arm_on zf hx pt ut rx
  have ay := arm_on zg hy pt ut ry
  have left : S.On Y x (T.atLabel z) := (S.on_extend (S.reverse_on on_route) ax).1
  have both : S.On x y (T.atLabel z) := (S.on_extend (S.reverse_on left) ay).1
  change T.rho 0 p x (T.atLabel z) + T.rho 0 p (T.atLabel z) y = T.rho 0 p x y at both
  have rev : T.rho 0 p (T.atLabel z) y = T.rho 0 p y (T.atLabel z) := S.sym _ _
  rw [← both,rev,arm_cost zf hx pt rx,arm_cost zg hy pt ry,← mul_add,← smul_sub,
    G_smul,abs_of_pos pt] at bound
  exact strict.not_ge (le_of_mul_le_mul_left bound pt)

end Oct.Motion.Spoke
