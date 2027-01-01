import MotionSpokeSplice

/-! All intrinsic pairs have a local supporting linear form in
the full space of label positions. The induction is on the number
of strictly closer labels for a fixed smooth metric at the base
development. It does not choose geodesics continuously. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Filter
open scoped Topology
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V}
    {p : V → XY} {a b z : V}

theorem first_leg (hp : Positive T.faces (Mesh.placement p)) (ne : a ≠ b) :
    ∃ z, a ≠ z ∧ T.between 0 p (T.atLabel a) (T.atLabel b) (T.atLabel z) ∧
      Direct p (T.atLabel a) (T.atLabel z) := by
  classical
  let S := T.surface 0 p hp
  let A := T.atLabel a
  let B := T.atLabel b
  let eligible : Finset V := Finset.univ.filter fun i => a ≠ i ∧ S.On A B (T.atLabel i)
  have target : b ∈ eligible := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,
    S.reverse_on (earlier_self T p b a)⟩
  obtain ⟨z,hz,best⟩ := Finset.exists_min_image eligible
    (fun i => S.d A (T.atLabel i)) ⟨b,target⟩
  obtain ⟨az,jump⟩ := (Finset.mem_filter.mp hz).2
  refine ⟨z,az,jump,S.straight_of_clear (T.at_inj.ne az) ?_⟩
  intro i hi
  change S.On A (T.atLabel z) (T.atLabel i) at hi
  by_cases ai : a = i
  · exact Or.inl (congrArg T.atLabel ai.symm)
  right
  by_contra iz
  have hit : i ∈ eligible := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ai,
    S.reverse_on (S.on_extend (S.reverse_on jump) (S.reverse_on hi)).2⟩
  have bound : S.d A (T.atLabel z) ≤ S.d A (T.atLabel i) := best i hit
  have pos : 0 < S.d (T.atLabel i) (T.atLabel z) := S.pos iz
  unfold Surface.On at hi
  linarith

def prior (T : Mesh V) (p : V → XY) (b a : V) :=
  Finset.univ.filter fun i => T.delta 0 p i b < T.delta 0 p a b

theorem decreases (hp : Positive T.faces (Mesh.placement p)) (az : a ≠ z)
    (jump : T.between 0 p (T.atLabel a) (T.atLabel b) (T.atLabel z)) :
    (prior T p b z).card < (prior T p b a).card := by
  have pos : 0 < T.delta 0 p a z := (T.surface 0 p hp).pos (T.at_inj.ne az)
  have less : T.delta 0 p z b < T.delta 0 p a b :=
    (lt_add_of_pos_left _ pos).trans_eq jump
  apply Finset.card_lt_card
  constructor
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans less⟩
  · intro sub
    have hit : z ∈ prior T p b a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,less⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (sub hit)).2

theorem calibrate (hp : Positive T.faces (Mesh.placement p)) (ne : a ≠ b) :
    ∃ z π W, Certificate T p a b z π W := by
  induction a using (measure (fun a => (prior T p b a).card)).wf.induction with
  | h a ih =>
    obtain ⟨z,az,jump,line⟩ := first_leg hp ne
    by_cases zb : z = b
    · subst z
      exact direct ne line
    obtain ⟨y,σ,W,tail⟩ := ih z (decreases hp az jump) zb
    exact ⟨z,extend hp az jump line tail⟩

theorem local_support (hp : Positive T.faces (Mesh.placement p)) (a b : V) :
    ∃ W : Pay V, W p = Tilt.base T p a b ∧ ∀ᶠ q in 𝓝 p, W q ≤ Tilt.base T q a b := by
  by_cases eq : a = b
  · subst b
    have diag (q : V → XY) : Tilt.base T q a a = 0 :=
      le_antisymm (Route.nil (face:=panel T.faces) (dev:=develop T.faces (Mesh.placement q)) _).bound
        (T.polygon.joined _ _ _).nonneg
    exact ⟨0,(diag p).symm,Eventually.of_forall fun q => (diag q).ge⟩
  obtain ⟨_,_,W,cert⟩ := calibrate hp eq
  exact ⟨W,cert.supports⟩

theorem local_array (hp : Positive T.faces (Mesh.placement p)) :
    ∃ W : V → V → Pay V, (∀ a b, W a b p = Tilt.base T p a b) ∧
      ∀ᶠ q in 𝓝 p, ∀ a b, W a b q ≤ Tilt.base T q a b := by
  choose W hw near using local_support hp
  exact ⟨W,hw,eventually_all.mpr fun a => eventually_all.mpr (near a)⟩

end Oct.Motion.Spoke
