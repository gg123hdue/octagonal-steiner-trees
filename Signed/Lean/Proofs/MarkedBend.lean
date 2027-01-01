import MarkedArm
import MarkedRefine

/-!
Replace a flat triangle ijv whose long edge ij is exterior by the two
segments iv, jv. The common endpoint v is an actual abstract label.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset

variable {V E : Type*} [DecidableEq V] [PseudoMetricSpace E]
  {D : Complex V} {p : V → Plane} {i j v : V} {t : ℝ}

def bent (i j v : V) : Complex V := {{i,v},{j,v}}

structure Bend (p : V → Plane) (i j v : V) (t : ℝ) : Prop where
  ij : i ≠ j
  iv : i ≠ v
  jv : j ≠ v
  middle : t ∈ Set.Ioo (0:ℝ) 1
  linear : p v = line (p i) (p j) t

theorem line_sub (x y : Plane) (t r : ℝ) :
    line x (line x y t) r = line x y (r*t) := by
  apply Plane.ext
  apply Prod.ext <;> simp [line] <;> ring

theorem line_back (x y : Plane) (t r : ℝ) :
    line y (line x y t) r = line x y (1-r*(1-t)) := by
  apply Plane.ext
  apply Prod.ext <;> simp [line] <;> ring

theorem edge_rep (p : V → Plane) (i j : V) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Represents p {i,j} (line (p i) (p j) r) := by
  have hi : i ∈ ({i,j}:Finset V) := by simp
  have hj : j ∈ ({i,j}:Finset V) := by simp
  exact ⟨_,blend_simplex (dirac_mem hi) (dirac_mem hj) hr,
    by rw [evaluate_blend,vertex_eval _ hi,vertex_eval _ hj]⟩

theorem edge_parameter (p : V → Plane) (ne : i≠j)
    (ha : ({i,j}:Finset V) ∈ D) (x : Point D) (hx : x.val ∈ simplex {i,j}) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, develop D p x = line (p i) (p j) u := by
  have total := hx.2.2
  simp [ne] at total
  have rel : x.val i = 1 - x.val j := by linarith
  refine ⟨x.val j,⟨hx.1 _,by linarith [hx.1 i]⟩,?_⟩
  rw [develop,← evaluate_subset p (in_vertices ha) hx]
  apply Plane.ext
  apply Prod.ext <;> simp [evaluate,line,ne,rel] <;> ring

theorem single_chord (a : Finset V) (p : V → Plane) (f : Plane → E) :
    chordal {a} p f := by
  intro x y
  exact ⟨[⟨a,mem_singleton_self _⟩],
    .one _ (singleton_simplex x.property) (singleton_simplex y.property)⟩

namespace Bend

theorem region_eq (h : Bend p i j v t) : region {tri i j v} p = region (bent i j v) p := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,w,hw,eq⟩ := region_cover hz
    rw [mem_singleton.mp ha] at hw eq
    have sum := hw.2.2
    simp [tri,h.ij,h.iv,h.jv] at sum
    have e : w i=1-(w j+w v) := by linarith
    let r := w j + t*w v
    have par : z = line (p i) (p j) r := by
      rw [← eq]
      apply Plane.ext
      apply Prod.ext <;> simp [evaluate,tri,h.ij,h.iv,h.jv,h.linear,e,line,r] <;> ring
    have lo : 0 ≤ r := add_nonneg (hw.1 _) (mul_nonneg h.middle.1.le (hw.1 _))
    have hi : r ≤ 1 := by
      unfold r
      linarith [hw.1 i,mul_le_of_le_one_left (hw.1 v) h.middle.2.le]
    rw [par]
    rcases le_total r t with u|u
    · have he : r/t ∈ Set.Icc (0:ℝ) 1 :=
        ⟨div_nonneg lo h.middle.1.le,(div_le_one h.middle.1).mpr u⟩
      have rep := edge_rep p i v he
      rw [h.linear,line_sub,div_mul_cancel₀ _ h.middle.1.ne'] at rep
      exact hull_region (mem_insert_self _ _) rep
    · have pos := sub_pos.mpr h.middle.2
      have he : (1-r)/(1-t) ∈ Set.Icc (0:ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hi) pos.le,(div_le_one pos).mpr (by linarith)⟩
      have rep := edge_rep p j v he
      rw [h.linear,line_back,div_mul_cancel₀ _ pos.ne',sub_sub_cancel] at rep
      exact hull_region (mem_insert_of_mem (mem_singleton_self _)) rep
  · intro hz
    obtain ⟨a,ha,u⟩ := region_cover hz
    have sub : a ⊆ tri i j v := by
      rcases mem_insert.mp ha with rfl|e
      · unfold tri;grind
      · rw [mem_singleton.mp e];unfold tri;grind
    exact hull_region (mem_singleton_self _) (Represents.onFace u sub)

theorem cross (h : Bend p i j v t) (x y : Point (bent i j v))
    (hx : x.val ∈ simplex {i,v}) (hy : y.val ∈ simplex {j,v}) :
    ∃ l, Route (panel (bent i j v)) (develop (bent i j v) p) x y l
      (dist (develop _ p x) (develop _ p y)) := by
  let D := bent i j v
  have l : ({i,v}:Finset V) ∈ D := mem_insert_self _ _
  have r : ({j,v}:Finset V) ∈ D := mem_insert_of_mem (mem_singleton_self _)
  let k : Label D := ⟨v,in_vertices l (by simp)⟩
  let z := asPoint D k
  have hz : develop D p z = p v := develop_vertex p k
  have u := Route.one (face:=panel D) (dev:=develop D p) (x:=x) (y:=z)
    ⟨_,l⟩ hx (dirac_mem (v:=v) (by simp))
  have w := Route.one (face:=panel D) (dev:=develop D p) (x:=z) (y:=y)
    ⟨_,r⟩ (dirac_mem (v:=v) (by simp)) hy
  obtain ⟨a,ha,ex⟩ := edge_parameter p h.iv l x hx
  obtain ⟨b,hb,ey⟩ := edge_parameter p h.jv r y hy
  have lt := mul_le_of_le_one_left h.middle.1.le ha.2
  have rt : t ≤ 1-b*(1-t) := by linarith [mul_le_of_le_one_left (sub_nonneg.mpr h.middle.2.le) hb.2]
  have cost : dist (develop D p x) (develop D p z) + dist (develop D p z) (develop D p y) =
      dist (develop D p x) (develop D p y) := by
    rw [ex,ey,hz,h.linear,line_sub,line_back,line_dist,line_dist,line_dist,
      abs_of_nonpos (sub_nonpos.mpr lt),abs_of_nonpos (sub_nonpos.mpr rt),
      abs_of_nonpos (sub_nonpos.mpr (lt.trans rt))]
    ring
  exact ⟨_,cost ▸ u.append w⟩

theorem chord (h : Bend p i j v t) : chordal (bent i j v) p id := by
  intro x y
  obtain ⟨a,ha,hx⟩ := x.property
  obtain ⟨b,hb,hy⟩ := y.property
  rw [bent,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact ⟨[⟨_,mem_insert_self _ _⟩],.one _ hx hy⟩
  · exact h.cross x y hx hy
  · obtain ⟨l,r⟩ := h.cross y x hy hx
    rw [dist_comm]
    exact ⟨_,r.reverse⟩
  · exact ⟨[⟨_,mem_insert_of_mem (mem_singleton_self _)⟩],.one _ hx hy⟩

end Bend
end Oct.Marked
