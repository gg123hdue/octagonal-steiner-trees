import BridgeShorter
/-! Normalize both pure endpoint systems by octagon symmetries and rule out all half-plane charts at the free junctions. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Collapse
open Oct.Lattice
open Oct.Motion (Colour ray)

def IsPure (t : ℝ) (a : Colour) := (t=0 ∧ a=0) ∨ (t=1 ∧ a=1)

theorem signed_move (b : Bool) : Move (signed b) := by
  cases b
  · exact neg_move
  · exact .base

theorem mirror_smul (s : ℝ) (v : V) : mirror (s • v) = s • mirror v := by
  ext <;> simp [mirror]

theorem motion_scale {f : V → V} (m : Move f) (s : ℝ) (v : V) :
    f (s • v)=s • f v := by
  induction m with
  | base => rfl
  | rot _ ih => simp only [cw_smul,ih]
  | ref _ ih => simp only [mirror_smul,ih]

theorem motion_zero {f : V → V} (m : Move f) : f 0=0 := by
  simpa using m.sub 0 0

theorem motion_plus {f : V → V} (m : Move f) (x y : V) : f (x+y)=f x+f y := by
  have neg : f (-y) = -f y := by
    simpa [motion_zero m] using m.sub 0 y
  rw [←sub_neg_eq_add,m.sub,neg,sub_neg_eq_add]

theorem spin_three (z : V) : Oct.Lattice.spin 3 z = (u*(z.2-z.1),u*(-z.1-z.2)) := by
  rw [Oct.Lattice.spin,spin_two]
  simp [cw,sub_eq_add_neg]

theorem upper_triple :
    Oct.Lattice.spin 3 (1,0) = ray 1 2 ∧ Oct.Lattice.spin 3 (0,-1) = ray 1 1 ∧ Oct.Lattice.spin 3 (-u,u) = ray 1 0 := by
  refine ⟨?_,?_,?_⟩
  · ext <;> simp [spin_three,ray]; ring
  · ext <;> simp [spin_three,ray]
  · ext <;> simp [spin_three,ray]
    unfold u
    nlinarith [r_sq]

/-- j is the other axis and z the remaining tripod direction. -/
theorem chart {t : ℝ} {a i : Colour} (pure : IsPure t a)
    (main : i=a ∨ i=2) (b : Bool) :
    ∃ j z : Colour, ∃ f : V → V,
    (j=a ∨ j=2) ∧ j≠i ∧ z≠i ∧ z≠j ∧ Move f ∧
    f (1,0)=signed b (ray t i) ∧
    f (0,1)=signed (!b) (ray t j) ∧
    f (u,-u)=signed (!b) (ray t z) := by
  suffices pair : ∃ j z : Colour, ∃ g : V → V,
      (j=a ∨ j=2) ∧ j≠i ∧ z≠i ∧ z≠j ∧ Move g ∧
      g (1,0)=ray t i ∧ g (0,-1)=ray t j ∧ g (-u,u)=ray t z by
    obtain ⟨j,z,g,hj,ji,zi,zj,mg,e,n,s⟩ := pair
    refine ⟨j,z,fun v => signed b (g v),hj,ji,zi,zj,(signed_move b).comp mg,?_,?_,?_⟩
    · exact congrArg (signed b) e
    · dsimp only
      rw [show ((0,1):V) = -((0,-1):V) by simp,mg.neg,n,signed_flip]
      cases b <;> simp [signed]
    · dsimp only
      rw [show ((u,-u):V) = -((-u,u):V) by simp,mg.neg,s,signed_flip]
      cases b <;> simp [signed]
  obtain ⟨e,n,s⟩ := upper_triple
  rcases pure with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases main with rfl|rfl
  · exact ⟨2,1,fun v => v,by decide,by decide,by decide,by decide,.base,rfl,
      by simp [ray],rfl⟩
  · exact ⟨0,1,mirror,by decide,by decide,by decide,by decide,mirror_move,
      by simp [mirror,ray],by simp [mirror,ray],by simp [mirror,ray]⟩
  · exact ⟨2,0,fun v => Oct.Lattice.spin 3 (mirror v),by decide,by decide,by decide,by decide,
      (spin_move 3).comp mirror_move,by simpa [mirror] using n,
      by simpa [mirror] using e,by simpa [mirror] using s⟩
  · exact ⟨1,0,Oct.Lattice.spin 3,by decide,by decide,by decide,by decide,spin_move 3,e,n,s⟩

theorem dot_zero_pair {v w n : V} (h : Oct.Lattice.det v w ≠0) (a : dot n v=0) (b : dot n w=0) :
    n=0 := by
  have x : n.1*Oct.Lattice.det v w=0 := by
    unfold dot at *;unfold Oct.Lattice.det
    linear_combination w.2*a-v.2*b
  have y : n.2*Oct.Lattice.det v w=0 := by
    unfold dot at *;unfold Oct.Lattice.det
    linear_combination v.1*b-w.1*a
  exact Prod.ext ((mul_eq_zero.mp x).resolve_right h) ((mul_eq_zero.mp y).resolve_right h)

theorem cross_no_wall {t : ℝ} {n : V} {a : Colour} (pure : IsPure t a)
    (h : ∀ b c, c=a ∨ c=2 → 0≤dot n (signed b (ray t c))) : n=0 := by
  have g (c : Colour) (p : c=a ∨ c=2) : dot n (ray t c)=0 := by
    have left := h false c p
    have right := h true c p
    simp only [signed,Bool.false_eq_true,ite_false,ite_true,dot_neg] at left right
    linarith
  apply dot_zero_pair _ (g a (.inl rfl)) (g 2 (.inr rfl))
  apply Oct.Motion.ray_transverse
  · rcases pure with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  · rcases pure with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  · rcases pure with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

theorem tripod_no_wall {t : ℝ} {n : V} {b : Bool} (h₀ : 0≤t) (h₁ : t≤1)
    (h : ∀ i, 0≤dot n (signed b (ray t i))) : n=0 := by
  have aux (m : V) (v : ∀ i, 0≤dot m (ray t i)) : m=0 := by
    have x := v 0
    have y := v 1
    have z := v 2
    simp [dot,ray] at x y z
    have le : m.1≤m.2 := y
    have nonpos : m.2≤0 := by
      by_contra! pos
      have d : -1+(1-u)*t<0 := by nlinarith [u_pos,u_lt]
      linarith [mul_neg_of_pos_of_neg pos d,
        mul_nonpos_of_nonneg_of_nonpos x (mul_nonpos_of_nonpos_of_nonneg
         (neg_nonpos.mpr h₀) u_pos.le)]
    exact Prod.ext (by change m.1=0;linarith) (by change m.2=0;linarith)
  cases b with
  | true => exact aux n h
  | false =>
    apply neg_eq_zero.mp
    apply aux
    intro i
    have v := h i
    simpa [signed,dot] using v

end Oct.Bridge.Collapse
