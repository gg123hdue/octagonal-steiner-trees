import OctDartsStart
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

open Oct.Fill.Loop

variable {g i j : ℕ} {s : Bool} {D : ℝ}

structure Pose2 where
  a : ℝ
  b : ℝ
  shift : V
  p : 0 < a
  q : 0 < b

def build2 (w : Pose2) (g i : ℕ) (s : Bool) : Block :=
  if s then
    ⟨w.shift,w.b,w.q,act g,act_move g⟩
  else ⟨-(w.a • (fid i).pt),w.a,w.p,id,.base⟩

def sample2 (g i : ℕ) : Pose2 :=
  ⟨val (value g i).x,val (value g i).y,readV (value g i).t,positiveX g i,positiveY g i⟩

theorem build_sample (g i : ℕ) (s : Bool) : build2 (sample2 g i) g i s = tile g i s := rfl

def assign (w : Pose2) (D : ℝ) : Config :=
  ⟨w.a/16,w.b/16,w.shift.1,w.shift.2,D/5⟩

def errorAt (w : Pose2) (g i : ℕ) (z : Plane) (s : Bool) (j : ℕ) :=
  dist ((build2 w g i s).place (fid j)) z

def probes (w : Pose2) (g i : ℕ) (D : ℝ) :=
  ∀ s, ∀ j ∈ required g i s, ∃ z ∈ part (build2 w g i (!s)), errorAt w g i z s j ≤ D

def extent (w : Pose2) (g i : ℕ) :=
  Metric.hausdorffDist (part (build2 w g i false)) (part (build2 w g i true))

def separationAt (w : Pose2) (g i : ℕ) (j : ℕ) :=
  dist ((build2 w g i false).place (fid i)) ((build2 w g i true).place (fid j))

theorem start_at (w : Pose2) (g i : ℕ) :
    ((build2 w g i false).place (fid i)).pt = 0 := by
  simp [build2,Block.place]

theorem assigned (w : Pose2) (g i : ℕ) (s : Bool) (j : ℕ) (D : ℝ) :
    atPt g i (assign w D) s j = ((build2 w g i s).place (fid j)).pt := by
  cases s
  · simp only [atPt,build2,Block.place,assign,cardPt,Bool.false_eq_true,ite_false,id_eq,
      read_sub,read_add,raw_eq]
    module
  simp only [atPt,build2,Block.place,assign,cardPt,ite_true,action,Prod.mk.eta]
  module

theorem gap_assigned (w : Pose2) (g i j : ℕ) (D : ℝ) :
    N (atPt g i (assign w D) true j) = separationAt w g i j := by
  rw [assigned,separationAt,dist_comm,Plane.dist_def,start_at,sub_zero]

theorem into_tests {w : Pose2} (m : probes w g i D) :
    meets g i (assign w D) := by
  intro s j hj
  obtain ⟨x,hx,h⟩ := m s j hj
  let z := (build2 w g i s).place (fid j)
  obtain ⟨k,hk,t⟩ := targets Move.base false hx z
  refine ⟨k,hk,?_⟩
  intro n hn
  obtain ⟨u,hu,h'⟩ := t n
  refine ⟨u,hu,?_⟩
  have h₀ := see_upper n hn (rel id z z - rel id z x)
  rw [rel_cost (F:=id) Move.base,see_sub] at h₀
  rw [assigned,assigned,see_sub]
  have key (x : Plane) : see n (rel id z x) = see n x.pt - see n z.pt :=
    see_sub n x.pt z.pt
  rw [key,key] at h₀
  change see n (rel id z x) ≤ see n (rel id z ((build2 w g i (!s)).place (fid u))) at h'
  rw [key,key] at h'
  change dist z x ≤ D at h
  change see n z.pt - _ ≤ 10*(D/5)
  linarith only [h,h',h₀]

theorem full_tests (w : Pose2) (g i : ℕ) :
    probes w g i (extent w g i) := by
  intro s j hj
  have h : (build2 w g i s).place (fid j) ∈ part (build2 w g i s) := by
    apply on_trace
    have u := required_tips hj
    simp [tips] at u
    simp [allVertices];omega
  have near (a b : Block) {x : Plane} (hx : x ∈ part a) :
      ∃ y ∈ part b, dist x y ≤ Metric.hausdorffDist (part a) (part b) := by
    rw [← ink_one a] at hx
    rw [← ink_one a,← ink_one b]
    exact LocalBound.direct_near (Layout.one a) (Layout.one b) x hx
  cases s
  · exact near _ _ h
  rw [extent,Metric.hausdorffDist_comm]
  exact near _ _ h

end Oct.One.Darts
#print axioms Oct.One.Darts.full_tests
#print axioms Oct.One.Darts.into_tests
