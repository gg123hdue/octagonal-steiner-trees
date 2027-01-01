import BridgeCutSides
/-! Rerooting an arm changes the sign but keeps the colour, parameter and both intrinsic prices. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray XY)
open Oct.Marked Oct.Smooth
open Oct.Extremal (dev cost plain plain_ultra)
open Oct.Arbor (anchors)
open scoped Classical


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m n : Option M}
  {u v w : Limb M J}

variable {V : Type} [DecidableEq V] {A : Motion.Mesh V} {a : Option M ↪ V}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}

def leaving (T : Topology M J) (x : Node M J) (e : M ⊕ J) :=
  if x = some e then -(T.sgn e) else T.sgn e

theorem leaving_unit (T : Topology M J) (x : Node M J) (e : M ⊕ J) :
    leaving T x e * leaving T x e = 1 := by
  unfold leaving;split <;> simp [T.unit]

theorem parent_unequal (T : Topology M J) (e : M ⊕ J) : T.parent e ≠ some e :=
  fun eq => (Arbor.below T e).ne (congrArg (Arbor.level T) eq)

theorem Across.neg (b : Across T e x y) : leaving T x e = -leaving T y e := by
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [leaving,parent_unequal]

theorem Across.exit (b : Across T e (joint j) y) :
    leaving T (joint j) e = -T.sgn (.inr j) := by
  rcases b with ⟨ew,_⟩|⟨ew,_⟩
  · have id : (.inr j : M ⊕ J) = e := Option.some.inj ew
    subst e
    simp [leaving,joint]
  · rw [ew,leaving,ite_eq_right (parent_unequal T e)]
    obtain ⟨s,rfl⟩ := T.outgoing.surjective e
    rcases s with _|⟨k,b⟩
    · simp [joint,Motion.Tree.parent] at ew
    · have jk : j=k := by simpa [joint,Motion.Tree.parent] using ew
      subst k
      exact T.flip j b

theorem Cyclic.distincts (b : Cyclic T τ e u.key v.key) :
    T.colour e ≠ T.colour u.key ∧ T.colour e ≠ T.colour v.key ∧
      T.colour u.key ≠ T.colour v.key := by
  have n : paint T τ e < 3 := (τ (T.colour e)).isLt
  have ht (x y : M ⊕ J) (s : T.colour x = T.colour y) : paint T τ x = paint T τ y :=
    congrArg (fun i => (τ i).val) s
  unfold Cyclic at b
  refine ⟨fun eq => ?_,fun eq => ?_,fun eq => ?_⟩ <;> have := ht _ _ eq <;> omega

theorem Fixed.directed (h : Fixed T A a p t l g) (b : Across T e x y) :
    A.coords p (g y) - A.coords p (g x) =
      (leaving T x e * l e) • ray t (T.colour e) ∧
    A.rho 0 p (g x) (g y) = G 0 (A.coords p (g y) - A.coords p (g x)) := by
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · constructor
    · rw [← neg_sub,h.diff,leaving,ite_eq_left rfl,neg_mul,neg_smul]
      rfl
    · rw [Rounded.G_sub_comm,h.diff,←h.chord]
      exact (A.reaches 0 p _ _).comm
  · rw [h.diff,h.chord,leaving,ite_eq_right (parent_unequal T _)]
    exact ⟨rfl,rfl⟩

end Oct.Bridge.Rooted
