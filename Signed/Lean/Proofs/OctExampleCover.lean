import OctExampleRays
import OctExampleData

/-! Evaluation of the ray tests gives an actual Hausdorff estimate. -/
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
variable {i j : ℕ} {u v w : Pose} {K L : List Pose}


theorem incoming_sound (_mv : v ∈ L) (sv : v.safe) {e : ℕ × ℕ}
    (seg : Plane.chords.join (decode (v.atN e.1)) (decode (v.atN e.2)) ⊆ ink (tree L))
    (h : incoming w u i v e) : Witness (ink (tree L)) err (decode (w.atN i)) (decode (u.atN i)) := by
  simp only [incoming,forwardOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨base,⟨test,non⟩⟩ := h
  let n := suggest (w.atN i-u.atN i) (v.ray e.1 e.2)
  obtain ⟨_,h1,h2⟩ := good_sound (show good (w.atN i-u.atN i) (v.ray e.1 e.2) n from test)
  have pos : 0 ≤ slide n := mul_nonneg unit_pos.le (div_nonneg (side_sound non) (by norm_num))
  rw [v.rod e.1 e.2] at seg
  rw [base] at h2 ⊢
  refine ⟨_,?_,h2⟩
  intro z hz
  have positive := v.lower sv
  by_cases eq : slide n = 0
  · rw [eq,show go (decode (v.atN e.1)) (readV (v.ray e.1 e.2)) 0 = decode (v.atN e.1) by simp [go]] at hz
    obtain ⟨t,_,rfl⟩ := hz
    simp [Plane.segmentMap]
    exact seg (Plane.chords.left _ _)
  obtain ⟨j,lo,hi,rfl⟩ := inside_ray hz (lt_of_le_of_ne pos (Ne.symm eq))
  exact seg (go_join _ _ (by linarith [err_pos]) lo (by linarith [err_pos]))

theorem traces_sound (_mu : u ∈ L) (sl : Ready L) (h : traces w u i L)
    (joint : decode (u.atN i) ∈ ink (tree L)) :
    Witness (ink (tree L)) err (decode (w.atN i)) (decode (u.atN i)) := by
  simp only [traces,Bool.or_eq_true] at h
  rcases h with small|hit
  · apply Witness.self joint
    rw [gap,← rate];exact mul_le_mul_of_nonneg_left (below_sound small) unit_pos.le
  obtain ⟨v,mv,b⟩ := List.any_eq_true.mp hit
  obtain ⟨e,me,test⟩ := List.any_eq_true.mp b
  have safe := List.all_eq_true.mp sl _ mv
  have rod := v.ink_rod safe mv e me
  simp only [Bool.or_eq_true] at test
  rcases test with cond|cond
  · exact incoming_sound mv safe rod cond
  exact incoming_sound mv safe (e:=e.swap) (fun _ h => rod (reverse h)) cond

theorem single_line (h : sameArm w u i j) : w.ray i j=u.ray i j ∧
    ∃ n, dist (decode (w.atN i)) (go (decode (u.atN i)) (readV (u.ray i j)) n) ≤ err ∧
      amount w.height/2+n ≤ amount u.height := by
  simp only [sameArm,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨dir,test⟩,margin⟩ := h
  have m := between_sound margin
  rw [val_sub,val_sub,val_add] at m
  obtain ⟨_,cap,cost⟩ := good_sound (show good (w.atN i-u.atN i) (u.ray i j) _ from test)
  exact ⟨dir,_,cost,by unfold amount;linarith only [cap,rate,mul_le_mul_of_nonneg_left m unit_pos.le]⟩

theorem rod_sound (sw : w.safe) (sl : Ready L) (mu : u ∈ L)
    (h : oriented w u L i j) (h' : oriented w u L j i)
    (target : Plane.chords.join (decode (u.atN i)) (decode (u.atN j)) ⊆ ink (tree L))
    (old : z ∈ Plane.chords.join (decode (w.atN i)) (decode (w.atN j))) :
    Covered (ink (tree L)) err z := by
  simp only [oriented,Bool.and_eq_true] at h h'
  obtain ⟨low,t0⟩ := h
  obtain ⟨high,t1⟩ := h'
  obtain ⟨e,small⟩ := single_line low
  obtain ⟨_,large⟩ := single_line high
  have anti : u.ray j i= -u.ray i j := by
    unfold Pose.ray;rw [neg_sub]
  rw [anti,read_neg] at large
  have hu := u.lower (List.all_eq_true.mp sl _ mu)
  have hw : 0 < amount w.height := by linarith [w.lower sw,err_pos]
  exact rod_control (by linarith [err_pos] : 0 < amount u.height) (by rw [w.rod,e]) (u.rod i j) hw
    (traces_sound mu sl t0 (target (Plane.chords.left _ _)))
    (traces_sound mu sl t1 (target (Plane.chords.right _ _))) target small large old

theorem compare_sound (sk : Ready K) (sl : Ready L) (h : compareAll K L) :
    Near (tree K) (tree L) err := by
  rintro z ⟨e,me,m⟩
  obtain ⟨_,mh,h0⟩ := List.mem_flatMap.mp me
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mh
  obtain ⟨u,mu,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp h w mw)
  have ok := List.all_eq_true.mp sk w mw
  have safe := List.all_eq_true.mp sl u mu
  rw [coded_rods] at h0
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp h0
  simp only [Bool.and_eq_true] at hit
  have poseOK := hit.2
  unfold closePose at poseOK
  have step := List.all_eq_true.mp poseOK v mv
  simp only [Bool.and_eq_true] at step
  obtain ⟨h1,h2⟩ := step
  simp only [w.place ok] at m
  exact rod_sound ok sl mu h1 h2 (u.ink_rod safe mu v mv) m

def auditPair (j : ℕ) : Bool := compareAll (plans j false) (plans j true) &&
    compareAll (plans j true) (plans j false)
set_option maxHeartbeats 30000000
theorem tube1 : auditPair 1 := by decide +kernel
theorem tube2 : auditPair 2 := by decide +kernel
theorem tube3 : auditPair 3 := by decide +kernel
theorem tube4 : auditPair 4 := by decide +kernel
end Oct.Example
#print axioms Oct.Example.compare_sound
#print axioms Oct.Example.tube4
