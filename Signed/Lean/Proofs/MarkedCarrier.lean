import MarkedDecode
import Mathlib.Topology.Separation.Hausdorff

/-!
A plane triangulation is embedded if a developed point has a unique global
barycentric vector. This permits recovery of the common support at a junction,
even at a tangency or on a diagonal.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked

variable {V : Type*} [DecidableEq V] {T : Complex V} {p : V → Plane}
variable {x : Plane} {a : Finset V}

def hull (p : V → Plane) (a : Finset V) : Set Plane := {x | Represents p a x}

omit [DecidableEq V] in
theorem closed_hull (p : V → Plane) (a : Finset V) : IsClosed (hull p a) :=
  ((compact_simplex a).image (continuous_evaluate p a)).isClosed

def region (T : Complex V) (p : V → Plane) : Set Plane :=
  Set.range (develop T p)

def Embedded (T : Complex V) (p : V → Plane) : Prop :=
  Function.Injective (develop T p)

/-- The minimal vertex support. Defined by positivity of at least one
barycentric coefficient vector, without making any choice of triangle. -/
def carrier (T : Complex V) (p : V → Plane) (x : Plane) : Finset V := by
  classical
  exact (vertices T).filter fun i => ∃ z : Point T, develop T p z = x ∧ z.val i ≠ 0

def address (T : Complex V) (p : V → Plane) (x : Plane) : Spot V Plane :=
  (carrier T p x,x)

theorem mem_carrier {i : V} :
    i ∈ carrier T p x ↔ i ∈ vertices T ∧ ∃ z : Point T, develop T p z=x ∧ z.val i ≠ 0 := by
  classical
  exact Finset.mem_filter

theorem hull_region (ha : a ∈ T) (h : x ∈ hull p a) : x ∈ region T p := by
  obtain ⟨w,hw,hx⟩ := h
  exact ⟨⟨w,a,ha,hw⟩,(evaluate_subset p (in_vertices ha) hw).symm.trans hx⟩

theorem region_cover (h : x ∈ region T p) : ∃ a ∈ T, x ∈ hull p a := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨a,ha,hw⟩ := z.property
  exact ⟨a,ha,z.val,hw,evaluate_subset p (in_vertices ha) hw⟩

theorem Embedded.carrier_sub (g : Embedded T p) (ha : a ∈ T) (h : x ∈ hull p a) :
    carrier T p x ⊆ a := by
  obtain ⟨w,hw,e⟩ := h
  intro i hi
  obtain ⟨_,z,hz,nz⟩ := mem_carrier.mp hi
  let u : Point T := ⟨w,a,ha,hw⟩
  have hu : develop T p u = x := (evaluate_subset p (in_vertices ha) hw).symm.trans e
  have eq : z = u := g (hz.trans hu.symm)
  rw [eq] at nz
  by_contra hn
  exact nz (hw.2.1 i hn)

theorem carrier_rep (h : x ∈ region T p) : Represents p (carrier T p x) x := by
  obtain ⟨z,hz⟩ := h
  have inc : carrier T p x ⊆ vertices T := fun _ hi => (mem_carrier.mp hi).1
  have pos := simplex_point z
  have zero : ∀ i, i ∉ carrier T p x → z.val i = 0 := by
    intro i hi
    by_contra hn
    have hv : i ∈ vertices T := by
      by_contra h'
      exact hn (pos.2.1 i h')
    exact hi (mem_carrier.mpr ⟨hv,z,hz,hn⟩)
  have hw : z.val ∈ simplex (carrier T p x) :=
    ⟨pos.1,zero,(Finset.sum_subset inc (fun i _ hi => zero i hi)).trans pos.2.2⟩
  exact ⟨z.val,hw,(evaluate_subset p inc hw).trans hz⟩

theorem carrier_nonempty (h : x ∈ region T p) : (carrier T p x).Nonempty := by
  obtain ⟨w,hw,_⟩ := carrier_rep h
  by_contra hn
  have h0 := Finset.not_nonempty_iff_eq_empty.mp hn
  have := hw.2.2
  simp [h0] at this

theorem Embedded.at_vertex (g : Embedded T p) {v : V} (hv : v ∈ vertices T) :
    carrier T p (p v) = {v} := by
  let u : Label T := ⟨v,hv⟩
  have h : develop T p (asPoint T u) = p v := develop_vertex p u
  ext i
  constructor
  · intro hi
    obtain ⟨_,z,hz,nz⟩ := mem_carrier.mp hi
    rw [g (hz.trans h.symm)] at nz
    by_contra hi
    have hin : i≠v := fun eq => hi (Finset.mem_singleton.mpr eq)
    exact nz (by simp [asPoint,dirac,u,hin])
  · intro hi
    rw [Finset.mem_singleton.mp hi]
    exact mem_carrier.mpr ⟨hv,asPoint T u,h,by simp [asPoint,dirac,u]⟩

theorem carrier_large (h : x ∈ region T p)
    (avoid : ∀ v ∈ vertices T, x ≠ p v) : 2 ≤ (carrier T p x).card := by
  have pos := Finset.card_pos.mpr (carrier_nonempty h)
  by_contra hn
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (show (carrier T p x).card=1 by omega)
  have mem : v ∈ carrier T p x := hv.symm ▸ Finset.mem_singleton_self _
  have a := carrier_rep h
  rw [hv] at a
  exact avoid v (mem_carrier.mp mem).1 a.vertex.symm

end Oct.Marked
