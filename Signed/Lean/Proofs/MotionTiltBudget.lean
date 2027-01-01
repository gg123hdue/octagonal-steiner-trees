import MotionTiltLimit
import BridgeFixedEquality

/-! The geometric budget and the auxiliary limit are expressed on
the same abstract labels, including all inactive labels in the
bottleneck closure. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Lattice Oct.Bridge.Rooted Oct.Arbor Filter
open Oct.Extremal (plain cost dev)
open scoped Topology
namespace Oct.Motion.Tilt

variable {M J V : Type} [DecidableEq V]
    {T : Mesh V} {a : Option M ↪ V} {A : Tree M J} {p : V → XY}

theorem plain_eq (T : Mesh V) (s : Finset V) (p : V → XY) :
    plain T.faces (s.image T.idx) p = price (base T p) s := by
  refine price_retract (base_symm T p)
    (fun i j => (T.polygon.joined (dev p) (asPoint T.faces i) (asPoint T.faces j)).comm)
    T.idx Subtype.val (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => rfl)

variable [Fintype M] [Fintype J]

theorem budget (h : p ∈ domain A T a) : Oct.alpha * price (base T p) (endsAt a) ≤ 1 := by
  obtain ⟨s,l,Y,u⟩ := h
  rw [← plain_eq]
  exact u.bound

theorem exact_cost (h : p ∈ equal A T a (endsAt a) Oct.alpha) :
    cost T.faces (anchors T a) p = 1 := by
  obtain ⟨⟨s,l,Y,u⟩,eq⟩ := h
  change Oct.alpha * price (base T p) (endsAt a) = 1 at eq
  rw [← plain_eq] at eq
  exact (u.equality eq.ge).1

variable [Fintype V] (D : Reward T)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {j : ι → ℕ} {q : ι → V → XY} {d : ℝ}

theorem saturate_domain (hj : Tendsto j l atTop) (hq : Tendsto q l (𝓝 p))
    (dom : ∀ᶠ i in l, q i ∈ domain A T a)
    (best : ∀ᶠ i in l, 1 + eps (j i) * d ≤ objective (endsAt a) Oct.alpha (j i) D (q i)) :
    p ∈ equal A T a (endsAt a) Oct.alpha ∧ d ≤ D.goal p := by
  have closed := (domain_compact A T a).isClosed.mem_of_tendsto hq dom
  obtain ⟨u,v⟩ := saturation D alpha_pos.le hj hq (dom.mono fun _ h => budget h) best
  exact ⟨⟨closed,u⟩,v⟩

theorem saturate_optimum (hj : Tendsto j l atTop) (hq : Tendsto q l (𝓝 p))
    (dom : ∀ᶠ i in l, q i ∈ domain A T a)
    (best : ∀ᶠ i in l, 1 + eps (j i) * d ≤ objective (endsAt a) Oct.alpha (j i) D (q i))
    (upper : ∀ x ∈ equal A T a (endsAt a) Oct.alpha, D.goal x ≤ d) :
    p ∈ equal A T a (endsAt a) Oct.alpha ∧ cost T.faces (anchors T a) p = 1 ∧ D.goal p = d := by
  obtain ⟨h,v⟩ := saturate_domain D hj hq dom best
  exact ⟨h,exact_cost h,(upper p h).antisymm v⟩

end Oct.Motion.Tilt
