import MarkedBridge
import Mathlib.Tactic.FieldSimp

/-!
An explicit far triangle for the octagonal metric. If all sites have
radius at most R, every point on a drawn segment has radius at most 3R.
The three new corners have radius at least 8R. We only use lower bounds
on the norm by the absolute coordinate values.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked

inductive Corner
| left | right | top
deriving DecidableEq

abbrev Nodes (I : Type*) := Corner ⊕ I

namespace Outer
open Corner
variable {I : Type*} [DecidableEq I] {f : I → Plane} {R : ℝ}

def origin : Plane := ⟨(0,0)⟩

def tri (I : Type*) [DecidableEq I] : Finset (Nodes I) :=
  {.inl left, .inl right, .inl top}

def corners (R : ℝ) : Corner → Plane
  | left => ⟨(-8*R,-8*R)⟩
  | right => ⟨(24*R,-8*R)⟩
  | top => ⟨(-8*R,24*R)⟩

def places (R : ℝ) (f : I → Plane) : Nodes I → Plane := Sum.elim (corners R) f

def send (i : I) : Nodes I → I := Sum.elim (fun _ => i) id

theorem mesh (I : Type*) [DecidableEq I] : TriMesh {tri I} := by
  constructor
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    simp [tri]
  · intro _ _ a ha b hb _ _ _ _ _
    exact Or.inl ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)

theorem vertices_tri (I : Type*) [DecidableEq I] :
    vertices ({tri I} : Complex (Nodes I)) = tri I := by simp [vertices]

theorem value (f : I → Plane) (R : ℝ) (w : Nodes I → ℝ)
    (hw : w ∈ simplex (tri I)) :
    (evaluate (places R f) (tri I) w).pt =
      (32*R*w (.inl right)-8*R,32*R*w (.inl top)-8*R) := by
  have hs := hw.2.2
  simp [tri] at hs
  apply Prod.ext <;>
    simp [evaluate,tri,places,corners] <;> nlinarith only [congrArg (R * ·) hs]

theorem embedding (f : I → Plane) (hr : 0 < R) :
    Embedded {tri I} (places R f) := by
  intro x y he
  have hx := simplex_point x
  have hy := simplex_point y
  rw [vertices_tri] at hx hy
  have e := congrArg Plane.pt he
  rw [develop,develop,vertices_tri,value _ _ _ hx,value _ _ _ hy] at e
  obtain ⟨er,et⟩ := Prod.mk.inj e
  have eqr := mul_left_cancel₀ (show 32*R ≠ 0 by positivity) (sub_left_inj.mp er)
  have eqt := mul_left_cancel₀ (show 32*R ≠ 0 by positivity) (sub_left_inj.mp et)
  apply Subtype.ext
  funext i
  cases i with
  | inl z =>
    cases z with
    | right => exact eqr
    | top => exact eqt
    | left =>
      have a := hx.2.2
      have b := hy.2.2
      simp [tri] at a b
      linarith
  | inr i =>
    have hn : Sum.inr i ∉ tri I := by simp [tri]
    exact (hx.2.1 _ hn).trans (hy.2.1 _ hn).symm

theorem bounds (z : Plane) : |z.pt.1| ≤ dist z origin ∧ |z.pt.2| ≤ dist z origin := by
  rw [Plane.dist_def]
  change _ ≤ Lattice.N (z.pt - 0) ∧ _ ≤ Lattice.N (z.pt - 0)
  rw [sub_zero]
  exact ⟨Lattice.fst_le_N _,Lattice.snd_le_N _⟩

theorem covers (f : I → Plane) (hr : 0 < R) (z : Plane) (hz : dist z origin ≤ 3*R) :
    z ∈ region {tri I} (places R f) := by
  let r := (z.pt.1+8*R)/(32*R)
  let t := (z.pt.2+8*R)/(32*R)
  let w : Nodes I → ℝ
    | .inl .left => 1-(r+t)
    | .inl .right => r
    | .inl .top => t
    | .inr _ => 0
  have x := abs_le.mp ((bounds z).1.trans hz)
  have y := abs_le.mp ((bounds z).2.trans hz)
  have hr' : 0 < 32 * R := by positivity
  have hw : w ∈ simplex (tri I) := by
    refine ⟨?_,?_,?_⟩
    · rintro (j|i)
      · cases j with
        | left =>
          change 0 ≤ 1 - (r+t)
          rw [sub_nonneg]
          dsimp only [r,t]
          rw [← add_div,div_le_iff₀ hr']
          linarith
        | right => exact div_nonneg (by linarith) hr'.le
        | top => exact div_nonneg (by linarith) hr'.le
      · exact le_rfl
    · rintro (j|i) hi
      · cases j <;> simp [tri] at hi
      · rfl
    · simp [tri,w]
  apply hull_region (Finset.mem_singleton_self _)
  refine ⟨w,hw,?_⟩
  apply Plane.ext
  rw [value _ _ _ hw]
  apply Prod.ext <;> dsimp [w,r,t] <;> field_simp <;> ring

theorem distant (hr : 0 < R) (k : Corner) : 8*R ≤ dist (corners R k) origin := by
  apply le_trans _ (bounds _).1
  cases k <;> dsimp [corners]
  · exact le_trans (by linarith) (neg_le_abs _)
  · exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (neg_le_abs _)

omit [DecidableEq I] in
theorem frame (hr : 0 < R) (hf : ∀ i, dist (f i) origin ≤ R) (root : I) :
    Frame (places R f) Sum.inr (send root) root := by
  refine ⟨fun _ => rfl,?_⟩
  rintro (k|i)
  · refine Or.inr ⟨rfl,?_⟩
    intro i j
    change dist (f i) (f j) ≤ dist (corners R k) (f j)
    linarith [dist_triangle (f i) origin (f j),dist_comm origin (f j),
      dist_triangle (corners R k) (f j) origin,distant hr k,hf i,hf j]
  · exact Or.inl ⟨i,rfl⟩

end Outer
end Oct.Marked
