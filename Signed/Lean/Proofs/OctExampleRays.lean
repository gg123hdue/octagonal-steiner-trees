import OctExampleCross

/-! A suggested projection onto an incident direction. The candidate
is not trusted: the two nonnegative comparisons and eight lower tests
are checked separately. The denominator 64 comes from the three model lengths. -/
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
variable {L K : List Pose}


def Pose.signal (a : Pose) (i : ℕ) := if a.twist then -a.frame.send (raw i) else a.frame.send (raw i)

def Pose.ray (a : Pose) (i j : ℕ) : Pair := a.signal j-a.signal i

theorem Pose.rod (a : Pose) (i j : ℕ) :
    decode (a.atN j)=go (decode (a.atN i)) (readV (a.ray i j)) (amount a.height) := by
  apply go_eq
  change coord (a.atN j)-coord (a.atN i)=_
  change unit • readV (a.anchor+timesV a.height (a.signal j))-
    unit • readV (a.anchor+timesV a.height (a.signal i))=
    (unit * val a.height) • readV (a.signal j-a.signal i)
  rw [← smul_sub,read_add,read_add,read_times,read_times,add_sub_add_left_eq_sub,read_sub,
    ← smul_sub,mul_smul]

theorem Pose.lower (a : Pose) (ok : a.safe) : 5*err ≤ amount a.height := by
  have h := a.valid ok
  rw [amount,radius,val_prod,val_int] at h
  norm_num at h
  unfold amount;linarith only [h]

theorem Pose.ink_rod (a : Pose) (ok : a.safe) (ma : a ∈ L)
    (e : ℕ × ℕ) (me : e ∈ allRods) :
    Plane.chords.join (decode (a.atN e.1)) (decode (a.atN e.2)) ⊆ ink (tree L) := by
  rw [← a.place ok,← a.place ok]
  intro z hz
  apply part_in (show a.realize ∈ tree L from List.mem_map.mpr ⟨a,ma,rfl⟩)

  exact ⟨(a.realize.place (fid e.1),a.realize.place (fid e.2)),
    by rw [coded_rods];exact List.mem_map.mpr ⟨e,me,rfl⟩,hz⟩

def mult64 (x : Alg) := prod (sint 64) x
def limit := mult64 price

/-- Integer coefficient for orthogonal projection, to be divided by 64. -/
def suggest (v d : Pair) : Alg :=
  let dp := prod v.1 d.1 + prod v.2 d.2
  let den := prod d.1 d.1 + prod d.2 d.2
  if den=(16,0) then prod (4,0) dp
  else if den=(64,0) then dp
  else prod (12,-8) dp

def good (v d : Pair) (n : Alg) : Bool :=
  between (-limit) n && between n limit &&
    below (timesV (sint 64) v - timesV n d) limit

def lineOK (v d : Pair) := good v d (suggest v d)
def forwardOK (v d : Pair) := lineOK v d && side (suggest v d)

def slide (n : Alg) : ℝ := unit * (val n/64)

theorem good_sound {v w d : Pair} {n : Alg} (cost : good (v-w) d n) :
    -err ≤ slide n ∧ slide n ≤ err ∧ dist (decode v) (go (decode w) (readV d) (slide n)) ≤ err := by
  simp only [good,Bool.and_eq_true] at cost
  obtain ⟨⟨u,b⟩,fit⟩ := cost
  have low := between_sound u
  have high := between_sound b
  have key := below_sound fit
  simp only [limit,mult64,val_neg,val_prod,val_int,read_sub,read_times] at low high key
  norm_num at low high key
  have np := unit_pos
  refine ⟨by unfold slide;linarith only [mul_le_mul_of_nonneg_left low np.le,rate],
    by unfold slide;linarith only [mul_le_mul_of_nonneg_left high np.le,rate],?_⟩
  rw [Plane.dist_def]
  change N (coord v - (coord w + slide n • readV d)) ≤ _
  rw [show coord v-(coord w+slide n • readV d)=
      (unit/64) • ((64:ℝ) • (readV v-readV w) - val n • readV d) by unfold coord slide;module,
    N_smul,abs_of_pos (div_pos unit_pos (by norm_num))]
  linarith only [mul_le_mul_of_nonneg_left key np.le,rate]

def sameArm (a b : Pose) (i j : ℕ) : Bool :=
  decide (a.ray i j = b.ray i j) &&
    lineOK (a.atN i-b.atN i) (b.ray i j) &&
    between a.height (b.height+b.height-price-price)

def incoming (a b : Pose) (i : ℕ) (c : Pose) (e : ℕ × ℕ) : Bool :=
  decide (b.atN i=c.atN e.1) &&
    forwardOK (a.atN i-b.atN i) (c.ray e.1 e.2)

def traces (a b : Pose) (i : ℕ) (L : List Pose) :=
  below (a.atN i-b.atN i) price ||
    L.any (fun c => allRods.any (fun e => incoming a b i c e || incoming a b i c e.swap))

def oriented (a b : Pose) (L : List Pose) (i j : ℕ) :=
  sameArm a b i j && traces a b i L

def closePose (a b : Pose) (L : List Pose) :=
  allRods.all fun e => oriented a b L e.1 e.2 && oriented a b L e.2 e.1

def compareAll (K L : List Pose) :=
  K.all (fun a => L.any (fun b => decide (a.frame=b.frame) && decide (a.twist=b.twist) && closePose a b L))

end Oct.Example
#print axioms Oct.Example.good_sound
#print axioms Oct.Example.Pose.ink_rod
