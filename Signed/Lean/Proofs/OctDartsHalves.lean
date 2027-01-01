import OctDartsExtra

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One.Darts
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

open Oct.Fill.Loop Oct.GridProof.Fine

variable {g i j : ℕ} {s : Bool} {x y u z : Plane} {D t : ℝ} {a b w : Pair}

def midpoint (x y : Plane) := Plane.segmentMap x y (1/2)

theorem inside_half (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (near : dist x z ≤ D) (half : dist (midpoint x y) z ≤ D) :
    dist (Plane.segmentMap x y t) z ≤ D := by
  have h := convex_pair x z (midpoint x y) z near half
    (k:=2*t) (by linarith) (by linarith)
  have e : Plane.segmentMap x (midpoint x y) (2*t) = Plane.segmentMap x y t := by
    apply Plane.ext
    ext <;> simp [midpoint,Plane.segmentMap] <;> ring
  rw [e,show Plane.segmentMap z z (2*t) = z by simp [Plane.segmentMap]] at h
  exact h

theorem paired {Y : Set Plane}
    (p : ∃ z ∈ Y, dist x z ≤ D ∧ dist (midpoint x y) z ≤ D)
    (q : ∃ z ∈ Y, dist y z ≤ D ∧ dist (midpoint y x) z ≤ D)
    (m : u ∈ Plane.chords.join x y) : ∃ z ∈ Y, dist u z ≤ D := by
  obtain ⟨t,⟨l,h⟩,rfl⟩ := m
  rcases le_total t (1/2) with a|a
  · obtain ⟨z,hz,b,c⟩ := p
    exact ⟨z,hz,inside_half l a b c⟩
  obtain ⟨z,hz,b,c⟩ := q
  rw [show Plane.segmentMap x y t = Plane.segmentMap y x (1-t) by
    apply Plane.ext;ext <;> simp [Plane.segmentMap] <;> ring]
  exact ⟨z,hz,inside_half (by linarith) (by linarith) b c⟩

def nearBoth (d : Alg) (a b w : Pair) :=
  below (a-w) (prod (sint 16) d) && below (a+b-(w+w)) (prod (sint 32) d)

theorem near_one {d : Alg} (h : below (a-w) (prod (sint 16) d)) :
    dist (point16 a) (point16 w) ≤ val d := by
  rw [gap16]
  have k := below_sound h
  rw [val_prod,val_int] at k
  norm_num at k
  linarith only [k]

theorem near_pair {d : Alg} (h : nearBoth d a b w) :
    dist (point16 a) (point16 w) ≤ val d ∧
    dist (midpoint (point16 a) (point16 b)) (point16 w) ≤ val d := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨near_one u,?_⟩
  have k := below_sound v
  rw [val_prod,val_int] at k
  norm_num at k
  rw [Plane.dist_def,show (midpoint (point16 a) (point16 b)).pt - (point16 w).pt =
      (1/32:ℝ) • readV (a+b-(w+w)) by
    simp only [point16,midpoint,Plane.segmentMap,read_sub,read_add];module,
    N_smul,abs_of_pos (by norm_num)]
  linarith only [k]

def keepers (g i : ℕ) (s : Bool) :=
  (if s then [(extraAt g).v] else []) ++ allVertices.map (digit g i s)

theorem keeper (sp : specialCell g i) (lt : g<8) (m : w ∈ keepers g i s) :
    point16 w ∈ part (tile g i s) := by
  rw [keepers,List.mem_append] at m
  rcases m with m|m
  · cases s
    · simp at m
    simp at m
    subst w
    exact has_extra sp lt
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
  exact inside g i s hj

def by_halves (g i : ℕ) (s : Bool) :=
  allRods.all fun e =>
    let tests := keepers g i (!s)
    let x := digit g i s e.1
    let y := digit g i s e.2
    (tests.any (nearBoth (value g i).d x y)) && tests.any (nearBoth (value g i).d y x)

set_option maxHeartbeats 160000000 in
theorem covered (sp : specialCell g i) (lt : g<8) (s : Bool) :
    by_halves g i s = true := by
  rcases sp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals first | omega | cases s <;> decide +kernel

theorem reach (sp : specialCell g i) (lt : g<8) (s : Bool) (m : u ∈ part (tile g i s)) :
    ∃ z ∈ part (tile g i (!s)), dist u z ≤ val (value g i).d := by
  obtain ⟨j,k,h,r⟩ := from_rod false m
  change u ∈ Plane.chords.join ((tile g i s).place (fid j)) ((tile g i s).place (fid k)) at r
  rw [realizes,realizes] at r
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (covered sp lt s) (j,k) h)
  obtain ⟨a,ha,pa⟩ := List.any_eq_true.mp p
  obtain ⟨b,hb,pb⟩ := List.any_eq_true.mp q
  exact paired ⟨_,keeper sp lt ha,near_pair pa⟩ ⟨_,keeper sp lt hb,near_pair pb⟩ r

end Oct.One.Darts
#print axioms Oct.One.Darts.reach
