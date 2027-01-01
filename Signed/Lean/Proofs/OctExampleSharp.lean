import OctExampleCover
import OctLocalSharp

/-! The displacement of the common site is detected by a norming covector.
Separation in the unperturbed diagram excludes every other site. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Example
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model
variable {i j : Plane}


open Oct.LocalBound
variable {n : ℕ}

theorem well_spaced (p : Layout s A P) (room : Room P err) :
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 80*err ≤ level s x y := by
  induction p with
  | one b =>
    intro x hx y hy ne
    rw [b.level_eq _ hx _ hy,Block.threshold,ite_eq_right ne]
    exact room _ (by simp)
  | @join s l r v U W P Q split h g check i j =>
    have test := split.valid h.tracks g.tracks check
    have left := i (fun a ma => room a (List.mem_append_left _ ma))
    have right := j (fun b mb => room b (List.mem_append_right _ mb))
    intro x hx y hy diff
    rcases split.either hx with hx|hx <;> rcases split.either hy with hy|hy
    · rw [split.project test x hx y hy];exact left _ hx _ hy diff
    · rw [split.cross test x hx y hy,split.project test x hx v split.both.1,
        split.flip.project test.flip v split.both.2 y hy]
      by_cases eq : x=v
      · subst x;exact le_max_of_le_right (right v split.both.2 y hy diff)
      exact le_max_of_le_left (left _ hx v split.both.1 eq)
    · rw [split.flip.cross test.flip x hx y hy,split.flip.project test.flip x hx v split.both.2,
        split.project test v split.both.1 y hy]
      by_cases eq : x=v
      · subst x;exact le_max_of_le_right (left v split.both.1 y hy diff)
      exact le_max_of_le_left (right _ hx v split.both.2 eq)
    rw [split.flip.project test.flip x hx y hy]
    exact right _ hx _ hy diff

theorem drift (hn : 1≤n) (hi : n≤4) :
    cap n*err ≤ dist (decode (start n)) (decode ((0,0),(0,0))) ∧
    dist (decode (start n)) (decode ((0,0),(0,0))) ≤ 3*err := by
  rw [gap,show (((0,0),(0,0)):Pair)=0 by rfl,sub_zero]
  constructor
  · have axis := N_major_y (readV (start n))
    have face := add_le_add (mul_le_mul_of_nonneg_left (le_abs_self (readV (start n)).1) q_nn) (neg_le_abs (readV (start n)).2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((show q*(readV (start n)).1+
      -(readV (start n)).2 ≤ _ from face).trans axis) unit_pos.le)
    interval_cases n <;> norm_num [unit,err,mag,val,readV,start,q,cap,u] <;> linarith only [r_sq]
  have out : below (start n) (prod (sint 3) price) := by interval_cases n <;> decide +kernel
  have chk := below_sound out
  rw [val_prod,val_int] at chk
  norm_num at chk
  linarith only [rate,mul_le_mul_of_nonneg_left chk unit_pos.le]

theorem far_terminal (p : Layout s A P) (_q : Layout t B Q)
    (mark : x ∈ s) (joint : y ∈ t) (lp : Room P err)
    (low : cap n*err ≤ dist y x) (high : dist y x ≤ 3*err) :
    cap n*err ≤ Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) := by
  have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (show (↑s : Set Plane).Nonempty from ⟨x,mark⟩)
    (show (↑t : Set Plane).Nonempty from ⟨y,joint⟩)
    s.finite_toSet.isBounded t.finite_toSet.isBounded
  by_contra! bad
  obtain ⟨z,hz,h⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' (show y ∈ (↑t : Set Plane) from joint) bad finite
  by_cases same : z=x
  · subst z;linarith [dist_comm y x]
  have far := (well_spaced p lp z hz x mark same).trans (under hz mark)
  linarith [dist_triangle z y x,dist_comm z y,err_pos]

theorem saturate (p : Layout s A P) (q : Layout t B Q) (lp : Room P err) (lq : Room Q err)
    (len : P.length = 2*n) (len' : Q.length = 2*n) (pq : Near P Q err) (qp : Near Q P err)
    (lo : cap n*err ≤ Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane)) :
    Metric.hausdorffDist (ink P) (ink Q) = err ∧
      Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) = cap n*err := by
  have up : Metric.hausdorffDist (ink P) (ink Q) ≤ err :=
    Metric.hausdorffDist_le_of_mem_dist err_pos.le pq qp
  have mid := sharp_hausdorff p q len.le len'.le
    (fun _ h => (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 80)).trans (lp _ h))
    (fun _ h => (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 80)).trans (lq _ h))
  rw [show 2*n/2=n by omega] at mid
  have pos : 0 < cap n := by linarith [one_cap n]
  have low := le_of_mul_le_mul_left (lo.trans mid) pos
  exact ⟨up.antisymm low,(mid.trans (mul_le_mul_of_nonneg_left up pos.le)).antisymm lo⟩

end Oct.Example
#print axioms Oct.Example.saturate
#print axioms Oct.Example.drift
