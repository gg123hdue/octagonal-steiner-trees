import MotionPositiveMove
import MotionExtremum

/-! Retriangulation at a saturated comparison extremum. The resulting
homeomorphism fixes each abstract label, preserves the development and
is an intrinsic isometry simultaneously for all segment metrics. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.Smooth Oct.MST Filter
open scoped Topology
namespace Oct.Motion
namespace Mesh

variable {V : Type} [DecidableEq V] [Fintype V] {T U : Mesh V} {p : V → XY}

structure Retile (T U : Mesh V) (p : V → XY) where
  homeo : T.Pt ≃ₜ U.Pt
  label : ∀ i, homeo (T.atLabel i) = U.atLabel i
  coords : ∀ x, U.coords p (homeo x) = T.coords p x

namespace Retile
variable (F : T.Retile U p)

def inverse : U.Retile T p where
  homeo := F.homeo.symm
  label i := by rw [← F.label,Homeomorph.symm_apply_apply]
  coords x := by rw [← F.coords,Homeomorph.apply_symm_apply]

theorem isometry {E : Type} [PseudoMetricSpace E] (φ : XY → E) (g : SegmentMetric φ)
    (x y : T.Pt) :
    U.travelDist p φ (F.homeo x) (F.homeo y) = T.travelDist p φ x y := by
  apply le_antisymm (T.nonexpanding p φ g U F.homeo F.homeo.continuous F.coords x y)
  have k := U.nonexpanding p φ g T F.homeo.symm F.homeo.symm.continuous
    F.inverse.coords (F.homeo x) (F.homeo y)
  rwa [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at k

theorem oct (x y : T.Pt) : U.oct p (F.homeo x) (F.homeo y) = T.oct p x y :=
  F.isometry _ oct_segments x y

theorem rho (s : ℕ) (x y : T.Pt) : U.rho s p (F.homeo x) (F.homeo y) = T.rho s p x y :=
  F.isometry _ (smooth_segments s) x y

include F in
theorem delta (s : ℕ) (i j : V) : U.delta s p i j = T.delta s p i j := by
  simpa only [F.label] using F.rho s (T.atLabel i) (T.atLabel j)

end Retile

namespace Atlas
variable {n : ℕ} {hp : Positive T.faces (placement p)} {o : T.Cycle} (A : Atlas o n p hp U)
  {r : V} (fill : Fills (o.survey r n p hp).arcs 0 (Fintype.card V-1))

def retile : T.Retile U p :=
  ⟨A.homeo fill,A.forward_label fill,A.homeo_coords fill⟩

theorem equilateral : U.Equilateral n p A.length := by
  intro i j ne e
  have h := (A.edges _ _ ne).mp e
  exact (Cycle.straight (T:=T) n p hp i j ne ((A.common i j ne).trans h.symm)).trans h

end Atlas
end Mesh

namespace Layout
variable {M J K : Type} [Fintype M] [Fintype J] [Fintype K]
  [DecidableEq M] [DecidableEq K]
  (z : Layout M J K) (T : Mesh (Labels M K)) (n : ℕ) (α : ℝ)

omit [Fintype J] in
theorem Rigid.retile {z : Layout M J K} {T : Mesh (Labels M K)} {n : ℕ}
    {hp : Positive T.faces (Mesh.placement z.p)} {o : T.Cycle}
    (h : z.Rigid (o.survey (.inl none) n z.p hp)) (ex : T.ExactSides o) :
    ∃ (U : Mesh (Labels M K)) (l : ℝ), 0 < l ∧ U.Equilateral n z.p l ∧
      (∀ i j, i ≠ j → bottle (T.delta n z.p) i j = l) ∧
      (∀ i j, i ≠ j → U.shares i j → T.delta n z.p i j = l) ∧
      Positive U.faces (Mesh.placement z.p) ∧ Nonempty (T.Retile U z.p) := by
  obtain ⟨U,⟨A⟩⟩ := h.atlas ex
  exact ⟨U,A.length,A.pos,A.equilateral,A.common,fun i j e => (A.edges i j e).mp,
    A.positive h.triangulation,⟨A.retile h.triangulation⟩⟩

theorem unit_forward (h : z.Regular T) (hp : Positive T.faces (Mesh.placement z.p))
    (ha : 0 ≤ α) (hmk : 2 ≤ Fintype.card M) (costOne : ∑ e, z.l e = 1)
    (slack : ∀ i, sqLen (z.p i) < 4)
    (maximal : ∀ a : Labels M K → XY, Positive T.faces (Mesh.placement a) →
      a (.inl none) = 0 → (∀ i, sqLen (a i) ≤ 4) → bill T a ≤ 1 →
      α * mass (bottle (T.delta n a)) (marked M K) ≤ α * mass (bottle (T.delta n z.p)) (marked M K) ∧
      (α * mass (bottle (T.delta n a)) (marked M K) = α * mass (bottle (T.delta n z.p)) (marked M K)
        → radii a ≤ radii z.p)) :
    (z.s = 0 ∨ z.s = 1) ∧ IsEmpty K ∧
      Fintype.card (Labels M K) = Fintype.card M + 1 ∧
      ∃ (U : Mesh (Labels M K)) (l : ℝ), 0 < l ∧ U.Equilateral n z.p l ∧
        (∀ i j, i ≠ j → bottle (T.delta n z.p) i j = l) ∧
        (∀ i j, i ≠ j → U.shares i j → T.delta n z.p i j = l) ∧
        Positive U.faces (Mesh.placement z.p) ∧
        ∃ F : T.Pt → U.Pt, (∀ i, F (T.atLabel i) = U.atLabel i) ∧
          (∀ x, U.coords z.p (F x) = T.coords z.p x) ∧
          (∀ x y, U.oct z.p (F x) (F y) ≤ T.oct z.p x y) := by
  suffices ∃ o : T.Cycle, o.r (.inl none) = 0 ∧ T.ExactSides o ∧
      z.Rigid (o.survey (.inl none) n z.p hp) by
    obtain ⟨o,_,ex,rigid⟩ := this
    obtain ⟨U,l,pos,unit,levels,edges,positive,⟨F⟩⟩ := rigid.retile ex
    exact ⟨rigid.pure,rigid.noFree,rigid.count,U,l,pos,unit,levels,edges,positive,
      F.homeo,F.label,F.coords,fun x y => (F.oct x y).le⟩
  refine z.rank_steiner T n α 0 (fun _ => 0) h hp ha le_rfl (Or.inl ?_) ?_ hmk
  · exact fun _ _ => ⟨0,Eventually.of_forall (fun _ => by simp)⟩
  have near : ∀ᶠ a in 𝓝 z.p, ∀ i, sqLen (a i) < 4 := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun a : Labels M K → XY => sqLen (a i)) := by
      unfold sqLen
      fun_prop
    exact c.continuousAt.eventually_lt continuousAt_const (slack i)
  filter_upwards [near] with q small eligible
  have eq : z.cost = 1 := z.cost_eq.trans costOne
  simpa only [value,zero_mul,add_zero] using
    maximal q eligible.1 eligible.2.1 (fun i => (small i).le) (eligible.2.2.trans_eq eq)

end Layout
end Oct.Motion
