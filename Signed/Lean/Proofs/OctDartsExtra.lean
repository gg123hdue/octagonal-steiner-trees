import OctDartsDrawing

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

variable {g i j k : ℕ} {s : Bool}

/-- A new point on the segment joining two coded vertices. -/
structure Extra where
  l : ℕ
  h : ℕ
  n : Alg
  d : Alg
  v : Pair

def extraAt : ℕ → Extra
  | 1 => ⟨0,6,(-447,320),(-228,204),((0,1736),(0,1736))⟩
  | 3 => ⟨5,9,(-1468,1041),(-871,643),((0,-1592),(0,1592))⟩
  | 5 => ⟨5,9,(8,-5),(5,-1),((0,-160),(0,-160))⟩
  | _ => ⟨5,9,(-100,72),(-31,26),(0,(736,0))⟩

def extraOK (g i : ℕ) (s : Bool) (r : Extra) :=
  decide ((r.l,r.h) ∈ allRods) &&
    active r.n && active (r.d-r.n) &&
    decide (timesV r.d (r.v-digit g i s r.l) =
      timesV r.n (digit g i s r.h-digit g i s r.l))

theorem includes {u : Extra} (m : extraOK g i s u) :
    point16 u.v ∈ part (tile g i s) := by
  simp only [extraOK,Bool.and_eq_true,decide_eq_true_eq] at m
  obtain ⟨⟨⟨edge,num⟩,den⟩,eq⟩ := m
  have l := active_pos num
  have t := active_pos den
  rw [val_sub] at t
  have p : 0 < val u.d := by linarith
  have v := congrArg readV eq
  rw [read_times,read_sub,read_times,read_sub] at v
  apply into_rod (tile g i s) false edge
  change _ ∈ Plane.chords.join ((tile g i s).place (fid u.l)) ((tile g i s).place (fid u.h))
  rw [realizes,realizes]
  refine ⟨val u.n / val u.d,⟨(div_pos l p).le,(div_le_one p).mpr (by linarith)⟩,?_⟩
  apply Plane.ext
  have key : (val u.n/val u.d) • (readV (digit g i s u.h)-readV (digit g i s u.l)) =
      readV u.v-readV (digit g i s u.l) := by
    rw [div_eq_inv_mul,mul_smul,← v,inv_smul_smul₀ p.ne']
  simp only [point16,Plane.segmentMap,← smul_sub]
  rw [smul_comm (val u.n / val u.d) (1/16:ℝ), key]
  module

theorem has_extra (sp : specialCell g i) (lt : g<8) :
    point16 (extraAt g).v ∈ part (tile g i true) := by
  apply includes
  rcases sp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  any_goals decide +kernel
  omega

def allVertices : List ℕ := [0,1,2,3,4,5,6,7,8,9]

theorem on_trace (a : Block) (hj : j ∈ allVertices) : a.place (fid j) ∈ part a := by
  obtain ⟨k,h⟩ := (show ∀ j ∈ allVertices, ∃ k ∈ allVertices,
    (j,k) ∈ allRods ∨ (k,j) ∈ allRods by decide +kernel) j hj
  rcases h.2 with v|v
  · exact into_rod a false v ⟨0,⟨le_rfl,zero_le_one⟩,by simp [Plane.segmentMap];rfl⟩
  exact into_rod a false v ⟨1,⟨zero_le_one,le_rfl⟩,by simp [Plane.segmentMap];rfl⟩

theorem inside (g i : ℕ) (s : Bool) (hj : j ∈ allVertices) :
    point16 (digit g i s j) ∈ part (tile g i s) := by
  rw [← realizes]
  exact on_trace _ hj

end Oct.One.Darts
#print axioms Oct.One.Darts.inside
#print axioms Oct.One.Darts.has_extra
