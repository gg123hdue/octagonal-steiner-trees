import OctLatticeEntry
import OctLatticeSplit

/-!
The actual leaf arm and its Euclidean angles realize the checker's front and back parameters.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

variable {ι : Type*} {E : ι → ι → Prop} {v : ι} {p : ι → ℝ × ℝ}
    {c : Chart E p v} (R : Rim c)
    {J X H : Type*} [Fintype H] [DecidableEq H] [DecidableEq X]
    {m : ι → X} {A : Pressure.Arms X H} {x : X → ℝ × ℝ}
    (P : Pressure.Pure A m x J) {t : ℝ}

namespace Rim

def displacement (i j : ℕ) := R.point j - R.point i

def rayAt (i : ℕ) := reflect c.reversed (leafVector P (R.key i))

def bearingAt (i : ℕ) :=
  direction (leafSign P (R.key i)) (swapIndex c.reversed (P.colour (R.key i)))

def part (G : Bridge.Geometry r t c.run) (i j : ℕ) :=
  eps G.M c.run i (R.displacement i) j

/-- The actual geometry and algebraic geometry refer to identical
labels, star lists and arm directions. Each checked front and back gives
the true lifted Euclidean angles through the selected triangular panel. -/
structure Grounded (G : Bridge.Geometry r t c.run) : Prop where
  size : G.M.m = R.m
  stars : G.M.star = R.star
  middle : G.middle = R.middle
  labels : ∀ i, G.M.label i = c.label (R.key i)
  heads : ∀ i, G.dir i = R.bearingAt P i
  angle : ∀ i, 1 ≤ i → i ≤ G.M.m →
    let first := Bridge.nextAt G.M.m i
    let last := Bridge.prevAt G.M.m i
    ∃ (a b : ℕ) (pre post : List ℕ), G.M.star i = pre++a::b::post ∧
      Occupied (R.displacement i) first last a b pre post (R.rayAt P i)
        ((G.front i:ℝ)+1-R.part G i first) ((G.back i:ℝ)+R.part G i last)

theorem actual_sectors (G : Bridge.Geometry r t c.run) (hr : 4 ≤ c.run)
    (stars : G.M.star = R.star) (labels : ∀ i, G.M.label i = c.label (R.key i))
    (i : ℕ) : FanSectors G.M c.run i (R.displacement i) := by
  intro a ha
  rw [stars] at ha
  rw [Bridge.Mesh.code,labels,labels]
  exact (c.heading (R.edge i a ha) hr).1

theorem ground (hr : 4 ≤ c.run) (enter : R.Entrance P)
    (G : Bridge.Geometry r t c.run)
    (size : G.M.m = R.m) (stars : G.M.star = R.star) (middle : G.middle = R.middle)
    (labels : ∀ i, G.M.label i = c.label (R.key i))
    (heads : ∀ i, G.dir i = R.bearingAt P i)
    (front : ∀ i, G.front i =
      offset G.M i c.run (Bridge.nextAt R.m i) (enter.a i) (G.dir i) (enter.pre i).length) :
    R.Grounded P G := by
  refine ⟨size,stars,middle,labels,heads,?_⟩
  intro i lo hi
  have hi' := hi.trans_eq size
  have hit := congrFun stars i |>.trans (enter.hit i lo hi')
  obtain ⟨l,hl,he⟩ := (R.routes P enter).shape i lo hi'
  have ray : R.rayAt P i = l • compass (G.dir i) := by
    rw [heads,bearingAt,compass_pure]
    exact he
  have hd : G.dir i < 8 := by rw [heads]; exact direction_lt _ _
  refine ⟨_,_,_,_,hit,?_⟩
  have occ := (R.actual_sectors G hr stars labels i).occupy (G.shape i lo hi)
    hit (enter.cone i lo hi') hd hl ray
  dsimp only [Bridge.Geometry.back,Bridge.Geometry.fan]
  rw [front,← size]
  exact occ

theorem part_opposite (G : Bridge.Geometry r t c.run) {i j : ℕ} (h : j ∈ G.M.star i) :
    R.part G j i = R.part G i j := by
  unfold part eps displacement
  rw [G.M.opposite h c.run,← neg_sub (R.point j) (R.point i),fraction_opposite]

theorem part_range {G : Bridge.Geometry r t c.run} (h : R.Grounded P G) (hr : 4 ≤ c.run)
    {i j : ℕ} (e : j ∈ G.M.star i) :
    0 < R.part G i j ∧ R.part G i j < 1 :=
  (R.actual_sectors G hr h.stars h.labels i j e).bounds

end Rim

end
end Oct.Lattice
