import MarkedReduceFan

/-! A flat boundary triangle collapses to two consecutive segments.
The replacement preserves the strictly convex calibration even at the
common endpoint. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Smooth Oct.Margin
variable {V : Type} [DecidableEq V] {p : V → Plane} {i j v : V} {t : ℝ}

namespace Bend

theorem smooth_line_dist (x y : Plane) (a b : ℝ) :
    dist (Rounded.ofPlane 0 (line x y a)) (Rounded.ofPlane 0 (line x y b)) =
      |a-b| * dist (Rounded.ofPlane 0 x) (Rounded.ofPlane 0 y) := by
  rw [dist_comm (Rounded.ofPlane 0 x) (Rounded.ofPlane 0 y)]
  rw [Rounded.dist_def,Rounded.dist_def]
  dsimp only [line]
  rw [add_sub_add_left_eq_sub,← sub_smul,Smooth.G_smul]

theorem test_cross (h : Bend p i j v t) (x y : Point (bent i j v))
    (hx : x.val ∈ simplex {i,v}) (hy : y.val ∈ simplex {j,v}) :
    ∃ l, Route (panel (bent i j v)) (Rounded.ofPlane 0 ∘ develop (bent i j v) p) x y l
      (dist (Rounded.ofPlane 0 (develop _ p x)) (Rounded.ofPlane 0 (develop _ p y))) := by
  let D := bent i j v
  have l : ({i,v}:Finset V) ∈ D := mem_insert_self _ _
  have r : ({j,v}:Finset V) ∈ D := mem_insert_of_mem (mem_singleton_self _)
  let k : Label D := ⟨v,in_vertices l (by simp)⟩
  let z := asPoint D k
  have hz : develop D p z = p v := develop_vertex p k
  have u := Route.one (face:=panel D) (dev:=Rounded.ofPlane 0 ∘ develop D p) (x:=x) (y:=z)
    ⟨_,l⟩ hx (dirac_mem (v:=v) (by simp))
  have w := Route.one (face:=panel D) (dev:=Rounded.ofPlane 0 ∘ develop D p) (x:=z) (y:=y)
    ⟨_,r⟩ (dirac_mem (v:=v) (by simp)) hy
  obtain ⟨a,ha,ex⟩ := edge_parameter p h.iv l x hx
  obtain ⟨b,hb,ey⟩ := edge_parameter p h.jv r y hy
  have lt := mul_le_of_le_one_left h.middle.1.le ha.2
  have rt : t ≤ 1-b*(1-t) := by linarith [mul_le_of_le_one_left (sub_nonneg.mpr h.middle.2.le) hb.2]
  let φ := Rounded.ofPlane 0
  have cost : dist (φ (develop D p x)) (φ (develop D p z)) + dist (φ (develop D p z)) (φ (develop D p y)) =
      dist (φ (develop D p x)) (φ (develop D p y)) := by
    dsimp only [φ]
    rw [ex,ey,hz,h.linear,line_sub,line_back,smooth_line_dist,smooth_line_dist,smooth_line_dist,
      abs_of_nonpos (sub_nonpos.mpr lt),abs_of_nonpos (sub_nonpos.mpr rt),
      abs_of_nonpos (sub_nonpos.mpr (lt.trans rt))]
    ring
  refine ⟨[⟨_,l⟩,⟨_,r⟩],?_⟩
  change Route _ _ _ _ _ (dist (φ (develop D p x)) (φ (develop D p y)))
  rw [←cost]
  exact u.append w

theorem test_chord (h : Bend p i j v t) : chordal (bent i j v) p (Rounded.ofPlane 0) := by
  intro x y
  obtain ⟨a,ha,hx⟩ := x.property
  obtain ⟨b,hb,hy⟩ := y.property
  rw [bent,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact ⟨[⟨_,mem_insert_self _ _⟩],.one _ hx hy⟩
  · exact h.test_cross x y hx hy
  · obtain ⟨l,r⟩ := h.test_cross y x hy hx
    rw [dist_comm]
    exact ⟨_,r.reverse⟩
  · exact ⟨[⟨_,mem_insert_of_mem (mem_singleton_self _)⟩],.one _ hx hy⟩

end Bend

end Oct.Marked
