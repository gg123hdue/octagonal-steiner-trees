import MotionFiber
import MotionOct

/-! The unbranched and open-chart hypotheses for actual points of a
positive mesh. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Filter
open scoped Topology
namespace Oct.Motion.Mesh
variable {V : Type} [DecidableEq V] [Finite V] (T : Mesh V) (p : V → XY)
  (hp : Positive T.faces (placement p)) {x : T.Pt}

include hp in
theorem fiber_chart (K : Set T.Pt) (hx : ∀ i, x ≠ T.atLabel i) :
    Fiber.Chart K (T.coords p) x := by
  obtain ⟨i,j,ne,h,g⟩ := T.two_positive x hx
  refine ⟨{y | T.Star x y},T.star_near _,?_⟩
  rintro y ⟨_,hy⟩ z ⟨_,hz⟩ eq
  obtain ⟨f,hf⟩ := panel_cover y
  obtain ⟨k,hk⟩ := panel_cover z
  refine hp f k (Or.inr ⟨{i,j},by simp [ne],?_,?_⟩) y hf z hk (Plane.ext eq)
  · exact Finset.insert_subset (T.pos_mem hf (hy i h))
      (Finset.singleton_subset_iff.mpr (T.pos_mem hf (hy j g)))
  · exact Finset.insert_subset (T.pos_mem hk (hz i h))
      (Finset.singleton_subset_iff.mpr (T.pos_mem hk (hz j g)))

include hp in
omit [Finite V] in
theorem lift_near_face (x : T.Pt) (f : Face T.faces) {A : Set T.Pt} (hx : A ∈ 𝓝 x) :
    ∀ᶠ v in 𝓝 (T.coords p x), ∀ y ∈ panel T.faces f, T.Star x y → T.coords p y = v → y ∈ A := by
  by_cases mem : x ∈ panel T.faces f
  case neg => exact Eventually.of_forall fun _ _ hy h => (mem (T.star_cover h hy)).elim
  obtain ⟨B,b,op,h⟩ := mem_nhds_iff.mp hx
  have bad : T.coords p x ∉ T.coords p '' (panel T.faces f ∩ Bᶜ) := by
    rintro ⟨y,⟨hy,hb⟩,e⟩
    have eq := hp f f (Or.inl rfl) y hy x mem (Plane.ext e)
    exact hb (eq.symm ▸ h)
  have closed := ((closed_panel f).inter op.isClosed_compl).isCompact
  filter_upwards [(closed.image (T.coords_cont p)).isClosed.isOpen_compl.mem_nhds bad]
    with v outside y hy _ e
  exact b (Classical.byContradiction fun no => outside ⟨y,⟨hy,no⟩,e⟩)

include hp in
omit [Finite V] in
theorem fiber_open {K : Set T.Pt} (hx : T.Interior x) (hk : K ∈ 𝓝 x) :
    Fiber.OpenAt K (T.coords p) x := by
  intro U hu
  have c : Continuous (fun v : XY => (p,v)) := continuous_const.prodMk continuous_id
  have near := eventually_all.mpr (fun f => T.lift_near_face p hp x f (inter_mem hk hu))
  filter_upwards [near,(c.tendsto (T.coords p x)).eventually (T.lift_interior p hp hx)]
    with v bound hv
  obtain ⟨y,star,eq⟩ := hv
  obtain ⟨f,hf⟩ := panel_cover y
  exact ⟨y,bound _ y hf star eq,eq⟩

end Oct.Motion.Mesh
