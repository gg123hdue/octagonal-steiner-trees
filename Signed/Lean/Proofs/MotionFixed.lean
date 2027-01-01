import MotionSmoothTree
import MotionGuard
import MotionOriginal

/-! A fixed signed topology, the same unit budget, and a second
objective. No changes of topology or minimization over competing
networks occur in the local comparison. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.MST Oct.Bridge.Rooted Filter
open scoped Topology
namespace Oct.Motion.Layout

variable {M J K : Type} [Fintype M] [Fintype J] [Fintype K]
  [DecidableEq M] [DecidableEq K]
  (z : Layout M J K) (T : Mesh (Labels M K)) (n : ℕ)
  (α ε : ℝ) (D : (Labels M K → XY) → ℝ)

/-- The first alternative needs a support only on motions admissible
for this fixed tree. The second is a minimum of selected bottlenecks. -/
def FixedBonus : Prop :=
  (∀ v : Labels M K → XY,
    (∀ᶠ t in 𝓝 (0 : ℝ), ∃ s l Y, Frozen z.T T (markMap M K) (z.p + t • v) s l Y) →
      ∃ c : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), D z.p + t * c ≤ D (z.p + t • v)) ∨
  ∃ (S : Finset (Labels M K × Labels M K)) (h : S.Nonempty), Omits T S ∧
    ∀ a, D a = least (bottle (T.delta n a)) S h

omit [Fintype K] in
theorem fixed_linear (L : (Option M → XY) →ₗ[ℝ] ℝ) (b : ℝ) :
    z.FixedBonus T n (fun a => L (a ∘ Sum.inl) + b) := by
  left
  intro v _
  refine ⟨L (v ∘ Sum.inl),Eventually.of_forall fun t => ?_⟩
  change L (z.p ∘ Sum.inl) + b + t * L (v ∘ Sum.inl) ≤
    L (z.p ∘ Sum.inl + t • (v ∘ Sum.inl)) + b
  rw [map_add,map_smul,smul_eq_mul]
  linarith

omit [Fintype K] in
theorem fixed_bottle (i j : Option M) :
    z.FixedBonus T n (fun a => bottle (T.delta n a) (.inl i) (.inl j)) := by
  right
  refine ⟨{(.inl i,.inl j)},Finset.singleton_nonempty _,?_,fun a => ?_⟩
  · intro x y _ _ hy
    constructor
    · intro e
      have eq : y = .inl j := congrArg Prod.snd (Finset.mem_singleton.mp e)
      exact hy (eq.symm ▸ Finset.mem_image.mpr ⟨_,Finset.mem_univ j,rfl⟩)
    · intro e
      have eq : y = .inl i := congrArg Prod.fst (Finset.mem_singleton.mp e)
      exact hy (eq.symm ▸ Finset.mem_image.mpr ⟨_,Finset.mem_univ i,rfl⟩)
  · simp [least]

theorem fixed_guard {c : T.Cycle} (ex : T.ExactSides c)
    (h : (Guard.tests (marked M K) c.r).Nonempty) :
    z.FixedBonus T n (fun a => least (bottle (T.delta n a)) _ h) :=
  Or.inr ⟨_,h,Guard.omits ex,fun _ => rfl⟩

def FixedMaximum : Prop :=
  ∀ a s l Y, Frozen z.T T (markMap M K) a s l Y →
    value T n α ε D a ≤ value T n α ε D z.p ∧
    (value T n α ε D a = value T n α ε D z.p → radii a ≤ radii z.p)

/-- The conclusion includes a label-preserving isometry for *every*
comparison norm, and a regular realization of the same signed tree. -/
theorem fixed_forward (h : z.Regular T) (hp : Positive T.faces (Mesh.placement z.p))
    (ha : 0 ≤ α) (he : 0 ≤ ε) (hmk : 2 ≤ Fintype.card M) (one : ∑ e, z.l e = 1)
    (slack : ∀ i, sqLen (z.p i) < 4)
    (hd : z.FixedBonus T n D) (hm : z.FixedMaximum T n α ε D) :
    (z.s = 0 ∨ z.s = 1) ∧ IsEmpty K ∧
      Fintype.card (Labels M K) = Fintype.card M + 1 ∧
      ∃ (U : Mesh (Labels M K)) (l : ℝ), 0 < l ∧ U.Equilateral n z.p l ∧
        (∀ i j, i ≠ j → bottle (T.delta n z.p) i j = l) ∧
        (∀ i j, i ≠ j → U.shares i j → T.delta n z.p i j = l) ∧
        Positive U.faces (Mesh.placement z.p) ∧
        Nonempty (T.Retile U z.p) ∧ Nonempty (z.Regular U) := by
  obtain ⟨W,hw,near⟩ := h.near_fixed hp one slack
  have adm : z.Admissible T n W D := by
    rcases hd with line|tests
    · exact Or.inl fun v hv => line v (hv.mp ((linear_path z.p v).eventually near))
    · exact Or.inr tests
  have best : z.Maximum T n W α ε D := by
    filter_upwards [near] with a lift feasible
    obtain ⟨s,l,Y,u⟩ := lift feasible
    exact hm a s l Y u
  obtain ⟨o,_,ex,rigid⟩ := z.rank_polygon T n W α ε D hp hw ha he adm best hmk
  obtain ⟨U,l,pos,unit,levels,edges,positive,⟨F⟩⟩ := rigid.retile ex
  exact ⟨rigid.pure,rigid.noFree,rigid.count,U,l,pos,unit,levels,edges,positive,
    ⟨F⟩,⟨h.retile F hp positive⟩⟩

end Oct.Motion.Layout
