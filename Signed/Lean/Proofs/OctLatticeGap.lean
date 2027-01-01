import OctLatticeAltitude
import OctLatticePolygon
import MarkedMetric

/-!
A uniform 3 - sqrt 2 lower bound for all nonincident vertex pairs.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset

variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane}

/-- The separation result itself needs neither local injectivity nor a
triangulated disk. All panels have three abstract vertices and unit sides. -/
structure UnitMesh (D : Complex V) (p : V → Plane) : Prop where
  size : ∀ a ∈ D, a.card = 3
  unit : ∀ i j, Side D i j → dist (p i) (p j) = 1

private theorem bary {a b i : V} {w : V → ℝ}
    (ha : a ≠ i) (hb : b ≠ i) (hab : a ≠ b) (h : w ∈ simplex {a,b,i}) :
    (evaluate p {a,b,i} w).pt = (p a).pt + w b • ((p b).pt-(p a).pt)
      + w i • ((p i).pt-(p a).pt) := by
  have he := h.2.2
  simp [ha,hb,hab] at he
  apply Prod.ext <;> simp [evaluate,ha,hb,hab]
  · linear_combination (p a).pt.1 * he
  · linear_combination (p a).pt.2 * he

theorem UnitMesh.panel_coordinate (h : UnitMesh D p) {f : Face D}
    {x y : Point D} (hx : x ∈ panel D f) (hy : y ∈ panel D f)
    {i : V} (hi : i ∈ f.val) :
    altitude * |x.val i - y.val i| ≤ dist (develop D p x) (develop D p y) := by
  have hc : (f.val.erase i).card = 2 := by rw [card_erase_of_mem hi,h.size f.val f.property]
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hc
  have h₁ : a ∈ f.val.erase i := by rw [he]; simp
  have h₂ : b ∈ f.val.erase i := by rw [he]; simp
  obtain ⟨ha,haf⟩ := mem_erase.mp h₁
  obtain ⟨hb,hbf⟩ := mem_erase.mp h₂
  have hf : f.val = {a,b,i} := by
    calc
      _ = insert i (f.val.erase i) := (insert_erase hi).symm
      _ = _ := by rw [he]; ext v; simp only [mem_insert,mem_singleton]; tauto
  have tri : UnitTri ((p b).pt-(p a).pt) ((p i).pt-(p a).pt) := by
    refine ⟨h.unit b a ⟨hab.symm,_,f.property,hbf,haf⟩,
      h.unit i a ⟨ha.symm,_,f.property,hi,haf⟩,?_⟩
    rw [sub_sub_sub_cancel_right]
    exact h.unit i b ⟨hb.symm,_,f.property,hi,hbf⟩
  have ev (w : Point D) (hw : w ∈ panel D f) :
      (develop D p w).pt = (p a).pt + w.val b • ((p b).pt-(p a).pt)
        + w.val i • ((p i).pt-(p a).pt) := by
    change w.val ∈ simplex f.val at hw
    rw [develop,← evaluate_subset p (in_vertices f.property) hw]
    rw [hf] at hw ⊢
    exact bary ha hb hab hw
  rw [Plane.dist_def,ev x hx,ev y hy]
  have heq (v w z k l : ℝ × ℝ) : v + w + z - (v + k + l) = w-k + (z-l) := by abel
  rw [heq,← sub_smul,← sub_smul]
  exact tri.coordinate _ _

/-- At most one coefficient in this difference can vary in a given panel. -/
def potential (D : Complex V) (i j : V) (x : Point D) :=
  altitude * (x.val i - x.val j)

theorem UnitMesh.panel_drop (h : UnitMesh D p) {i j : V}
    (hn : i ≠ j) (hij : ¬ Side D i j) {f : Face D}
    {x y : Point D} (hx : x ∈ panel D f) (hy : y ∈ panel D f) :
    potential D i j x - potential D i j y ≤ dist (develop D p x) (develop D p y) := by
  unfold potential
  by_cases hi : i ∈ f.val
  · have hj : j ∉ f.val := fun h => hij ⟨hn,_,f.property,hi,h⟩
    rw [hx.2.1 _ hj,hy.2.1 _ hj,sub_zero,sub_zero,← mul_sub]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) altitude_pos.le).trans
      (h.panel_coordinate hx hy hi)
  rw [hx.2.1 _ hi,hy.2.1 _ hi,← mul_sub,sub_sub_sub_cancel_left]
  by_cases hj : j ∈ f.val
  · rw [dist_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) altitude_pos.le).trans
      (h.panel_coordinate hy hx hj)
  rw [hx.2.1 _ hj,hy.2.1 _ hj,sub_zero,mul_zero]
  exact dist_nonneg

theorem UnitMesh.route_drop (h : UnitMesh D p) {i j : V}
    (hn : i ≠ j) (hij : ¬ Side D i j)
    {x y : Point D} {l : List (Face D)} {s : ℝ}
    (route : Route (panel D) (develop D p) x y l s) :
    potential D i j x - potential D i j y ≤ s := by
  induction route with
  | nil => simp
  | step f hx hy _ ih => linarith only [h.panel_drop hn hij hx hy,ih]

theorem UnitMesh.nonedge (h : UnitMesh D p) {i j : Label D}
    (hn : i ≠ j) (hij : ¬ link D i j)
    (join : Joined (panel D) (develop D p) (asPoint D i) (asPoint D j)) :
    3-r ≤ labelDist D p i j := by
  have hd : i.val ≠ j.val := fun e => hn (Subtype.ext e)
  have he : 3-r = potential D i.val j.val (asPoint D i) -
      potential D i.val j.val (asPoint D j) := by
    rw [← altitude_twice]
    simp [potential,asPoint,dirac,hd,hd.symm]
  rw [he]
  exact join.lower (fun t => h.route_drop hd hij t)

theorem UnitMesh.edge (h : UnitMesh D p) {i j : Label D} (he : link D i j) :
    labelDist D p i j = 1 := by
  obtain ⟨hn,s,hs,hi,hj⟩ := he
  rw [labelDist,pathDist,intrinsic_same_face (dev:=develop D p) (face:=panel D)
    (⟨s,hs⟩ : Face D) (x:=asPoint D i) (y:=asPoint D j) (dirac_mem hi) (dirac_mem hj),
    develop_vertex,develop_vertex]
  exact h.unit _ _ ⟨hn,s,hs,hi,hj⟩

theorem UnitMesh.intrinsic (h : UnitMesh D p) (d : Polygon D) {i j : Label D} (hn : i ≠ j) :
    1 ≤ labelDist D p i j ∧ (labelDist D p i j = 1 ↔ link D i j) := by
  by_cases ha : link D i j
  · simp [h.edge ha,ha]
  have hgt := altitude_gap.trans_le (h.nonedge hn ha (d.joined p _ _))
  exact ⟨hgt.le,iff_of_false hgt.ne' ha⟩

end
end Oct.Lattice
