import OctSoloFinal
import OctDartsForms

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

variable {g i j : ℕ} {s : Bool} {p : Config}

theorem act_move (g : ℕ) : Move (act g) := by
  have h : Move (hand g) := by
    change Move (fun v => hand g v)
    by_cases c : g<4
    · simpa only [hand,c,ite_true] using (show Move (fun v : V => v) from Move.base)
    simpa only [hand,c,ite_false] using flipY_move
  have h' := (flipX_move.comp swap_move).comp h
  unfold act
  have l : g%4 < 4 := Nat.mod_lt _ (by decide)
  generalize g%4 = m at *
  interval_cases m
  · exact h
  · exact turn_move.comp h
  · exact h'
  · exact turn_move.comp h'

def standard (g i : ℕ) (w : Values) (hx : 0 < val w.x) (hy : 0 < val w.y) (s : Bool) : Block :=
  if s then
    ⟨readV w.t,val w.y,hy,act g,act_move g⟩
  else
    ⟨-(val w.x • (fid i).pt),val w.x,hx,id,.base⟩

def coord (g i : ℕ) (w : Values) (s : Bool) (j : ℕ) : Pair :=
  if s then timesV (sint 16) w.t + timesV w.y (cardPt g i true j)
  else timesV w.x (cardPt g i false j)

theorem known (g i : ℕ) (w : Values) (hx : 0 < val w.x) (hy : 0 < val w.y)
    (s : Bool) (j : ℕ) :
    (standard g i w hx hy s).place (fid j) = point16 (coord g i w s j) := by
  apply Plane.ext
  cases s
  · simp only [Block.place,standard,point16,coord,cardPt,Bool.false_eq_true,ite_false,
      read_times,read_sub,read_add,raw_eq,id_eq]
    module
  simp only [Block.place,standard,point16,coord,ite_true,read_add,read_times,action,
    cardPt,val_int]
  norm_num
  module

theorem positiveX (g i : ℕ) : 0 < val (value g i).x := by
  apply active_pos
  unfold value
  split <;> decide +kernel

theorem positiveY (g i : ℕ) : 0 < val (value g i).y := by
  apply active_pos
  unfold value
  split <;> decide +kernel

def tile (g i : ℕ) := standard g i (value g i) (positiveX g i) (positiveY g i)
def digit (g i : ℕ) := coord g i (value g i)

theorem realizes (g i : ℕ) (s : Bool) (j : ℕ) :
    (tile g i s).place (fid j) = point16 (digit g i s j) :=
  known g i _ _ _ s j

end Oct.One.Darts
#print axioms Oct.One.Darts.realizes
