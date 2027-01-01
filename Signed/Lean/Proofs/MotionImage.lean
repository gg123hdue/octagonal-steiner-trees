import MotionPatch
import MotionSign
import MotionSeed

/-! The sector has nonempty interior and develops onto its triangle.
The actual correspondence uses an abstract triangle of the target
mesh, so distinct sheets remain distinct. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Filter
open scoped Topology
namespace Oct.Motion.Mesh.Cycle.Sector

variable {V : Type} [DecidableEq V] [Fintype V] {T U : Mesh V} {n : ℕ}
  {p : V → XY} {hp : Positive T.faces (placement p)} {o : T.Cycle}
  {a b c : V} {x : T.Pt} (g : o.Sector n p hp a b c)
  {f : Face U.faces} {y : U.Pt}

theorem seed (ex : T.ExactSides o) : ∃ x ∈ g.K, x ∉ g.E := by
  obtain ⟨f,x,k,hx,hz,out,mem,pos⟩ := g.base.seed ex ⟨g.left.ordered,g.right.ordered⟩
  have l := g.left.negative_at g.base g.lenL (k:=c) (Or.inr rfl)
    (g.left.neg c (Or.inr g.right.ordered)) (g.base.contained _ hz) (out _) (out _)
  have r := g.right.negative_at g.base g.lenR (k:=a) (Or.inl rfl)
    (g.right.neg a (Or.inl g.left.ordered)) (g.base.contained _ hz) (out _) (out _)
  have keep (w : V → ℝ) (h : T.sweep w x < 0) :
      ∀ᶠ t in 𝓝 (0:ℝ), (1-t)*T.sweep w x + t*w k < 0 := by
    have c : Continuous (fun t : ℝ => (1-t)*T.sweep w x + t*w k) := by fun_prop
    exact c.continuousAt.eventually_lt continuousAt_const (by simpa)
  have gt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have lt : ∀ᶠ t in 𝓝 (0:ℝ), t < 1 := gt_mem_nhds zero_lt_one
  obtain ⟨t,ht,hu,hl,hr⟩ := (gt.and
    ((lt.and ((keep _ l).and (keep _ r))).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨y,_,eq,_⟩ := T.blend p ht.le hu.le hx
    (show T.atLabel k ∈ panel T.faces f from dirac_mem mem)
  have b : 0 < T.sweep g.base.w y := by
    rw [T.sweep_mix _ eq,T.sweep_label,show T.sweep g.base.w x = 0 from hz,mul_zero,zero_add]
    exact mul_pos ht pos
  have d : T.sweep g.left.w y < 0 := by rwa [T.sweep_mix _ eq,T.sweep_label]
  have e : T.sweep g.right.w y < 0 := by rwa [T.sweep_mix _ eq,T.sweep_label]
  exact ⟨y,⟨b.le,d.le,e.le⟩,fun h => h.elim b.ne' (fun u => u.elim d.ne e.ne)⟩

theorem image (ex : T.ExactSides o) : T.coords p '' g.K = {v | g.tile.closed v} := by
  ext v
  exact ⟨by rintro ⟨x,hx,rfl⟩;exact (g.region ex).bounded hx,(g.region ex).onto (g.seed ex)⟩

theorem forward (ex : T.ExactSides o) (face : U.Triangle f a b c) (hx : x ∈ g.K) :
    ∃ y ∈ panel U.faces f, U.coords p y = T.coords p x := by
  have d := (g.region ex).bounded hx
  exact U.tri_inverse p face g.nonzero (d 0) (d 1) (d 2)

theorem backward (ex : T.ExactSides o) (face : U.Triangle f a b c) (hy : y ∈ panel U.faces f) :
    ∃ x ∈ g.K, T.coords p x = U.coords p y := by
  obtain ⟨u,v,w⟩ := U.face_values p face hy g.nonzero
  apply (g.region ex).onto (g.seed ex)
  intro i
  fin_cases i
  · exact (hy.1 a).trans_eq u.symm
  · exact (hy.1 b).trans_eq v.symm
  · exact (hy.1 c).trans_eq w.symm

theorem injective (ex : T.ExactSides o) : Set.InjOn (T.coords p) g.K :=
  (g.region ex).injective

end Oct.Motion.Mesh.Cycle.Sector
