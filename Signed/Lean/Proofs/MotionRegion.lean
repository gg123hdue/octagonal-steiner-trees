import MotionTile
import MotionFiber

/-! A closed region with unbranched development off the three corner
images and with one-to-one boundary is itself developed one-to-one.
The proof tests fibers along rays to the middle of a side. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace Oct.Motion.Tile
variable {X : Type} [TopologicalSpace X] [T2Space X]
  {K E : Set X} {f : X → XY} {d : Tile}

structure Region (d : Tile) (K E : Set X) (f : X → XY) : Prop where
  compact : IsCompact K
  cont : Continuous f
  side : ∀ x ∈ K, x ∈ E → d.closed (f x) ∧ ¬ d.inside (f x)
  faithful : Set.InjOn f (K ∩ E)
  charts : ∀ x ∈ K, ¬d.corner (f x) → Fiber.Chart K f x
  openMap : ∀ x ∈ K, x ∉ E → Fiber.OpenAt K f x

theorem improve (d : Tile) (i : Fin 3) {x : XY} (k : d.test i x ≤ 0)
    {U : Set XY} (hu : U ∈ 𝓝 x) : ∃ y ∈ U, d.test i y < d.test i x := by
  have c : Continuous (fun t : ℝ => mix t (d.vertex i) x) := by unfold mix; fun_prop
  have near : ∀ᶠ t in 𝓝 (1:ℝ), mix t (d.vertex i) x ∈ U :=
    (c.tendsto 1).eventually (by simpa [mix] using hu)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,v⟩ := (pos.and (near.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_,v,?_⟩
  rw [d.affine,d.at_vertex,ite_eq_left rfl]
  nlinarith

namespace Region
variable (h : d.Region K E f)

include h in
omit [T2Space X] in
theorem bounded {x : X} (hx : x ∈ K) : d.closed (f x) := by
  intro i
  obtain ⟨y,hy,minimal⟩ := h.compact.exists_isMinOn ⟨x,hx⟩
    ((d.cont i).comp h.cont).continuousOn
  by_contra! bad
  have neg : d.test i (f y) < 0 := (minimal hx).trans_lt bad
  have away : y ∉ E := fun e => neg.not_ge ((h.side y hy e).1 i)
  obtain ⟨_,⟨z,⟨hz,_⟩,rfl⟩,lt⟩ := d.improve i neg.le (h.openMap _ hy away Set.univ univ_mem)
  exact lt.not_ge (minimal hz)

include h in
omit [T2Space X] in
theorem strict {x : X} (hx : x ∈ K) (e : x ∉ E) : d.inside (f x) := by
  intro i
  by_contra! bad
  obtain ⟨_,⟨z,⟨hz,_⟩,rfl⟩,lt⟩ := d.improve i bad (h.openMap _ hx e Set.univ univ_mem)
  exact (lt.trans_le bad).not_ge (h.bounded hz i)

include h in
omit [T2Space X] in
theorem opens {p : XY} (k : d.inside p) (x : X) (hx : x ∈ K) (e : f x = p) :
    Fiber.OpenAt K f x := by
  subst p
  exact h.openMap _ hx (fun q => (h.side _ hx q).2 k)

include h in
omit [T2Space X] in
theorem simple {p : XY} (k : ¬d.inside p) : Fiber.Simple K f p := by
  intro x hx y hy e v
  have bd (z : X) (hz : z ∈ K) (eq : f z = p) : z ∈ E :=
    Classical.byContradiction fun n => k (eq ▸ h.strict hz n)
  exact h.faithful ⟨hx,bd x hx e⟩ ⟨hy,bd y hy v⟩ (e.trans v.symm)

include h in
theorem injective : Set.InjOn f K := by
  intro x hx y hy eq
  by_cases k : d.inside (f x)
  case neg => exact h.simple k x hx y hy rfl eq.symm
  let g := fun t : ℝ => mix t (f x) d.midpoint
  have hg : Continuous g := by unfold g mix; fun_prop
  have gt : g 1 = d.midpoint := by simp [g,mix]
  have st (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : d.inside (g t) :=
    d.inside_mix k d.middle.1 ht.1 ht.2
  have chart (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (z : X) (hz : z ∈ K) (e : f z = g t) :
      Fiber.Chart K f z := by
    apply h.charts z hz
    rw [e]
    rcases ht.2.eq_or_lt with rfl|lt
    · rw [gt]; exact d.middle.2.2
    exact d.not_corner (st t ⟨ht.1,lt⟩)
  have u := Fiber.single_along h.compact h.cont hg chart (fun t ht => h.opens (st t ht))
    (by rw [gt]; exact h.simple d.middle.2.1)
  rw [show g 0 = f x by simp [g,mix]] at u
  exact u _ hx _ hy rfl eq.symm

include h in
omit [T2Space X] in
theorem onto (seed : ∃ x ∈ K, x ∉ E) {p : XY} (k : d.closed p) : p ∈ f '' K := by
  obtain ⟨x,hx,hnot⟩ := seed
  have hi := h.strict hx hnot
  have fills (y : XY) (hy : d.inside y) : y ∈ f '' K := by
    let g := fun t : ℝ => mix t (f x) y
    have hg : Continuous g := by unfold g mix; fun_prop
    have st (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : d.inside (g t) := by
      rcases ht.2.eq_or_lt with rfl|lt
      · simpa [g,mix] using hy
      exact d.inside_mix hi (fun i => (hy i).le) ht.1 lt
    have u := Fiber.image_along h.compact h.cont hg (fun t ht => h.opens (st t ht))
      ⟨x,hx,by simp [g,mix]⟩
    simpa [g,mix] using u
  have c : Continuous (fun t : ℝ => mix t (f x) p) := by unfold mix; fun_prop
  have near : ∀ᶠ t : ℝ in 𝓝[<] 1, mix t (f x) p ∈ f '' K := by
    have lt : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
    have pos : ∀ᶠ t : ℝ in 𝓝 (1:ℝ), 0 < t := lt_mem_nhds zero_lt_one
    filter_upwards [lt,pos.filter_mono nhdsWithin_le_nhds] with t ht u
    exact fills _ (d.inside_mix hi k u.le ht)
  have lim := (c.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Set.Iio 1))
  simpa [mix] using (h.compact.image h.cont).isClosed.mem_of_tendsto lim near

end Region
end Oct.Motion.Tile
