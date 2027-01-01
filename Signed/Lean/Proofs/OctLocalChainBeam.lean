import OctGridChain
import OctExample

/-! Ray certificates. A convex combination of two adjacent facets is
allowed in addition to the eight original facets. This certifies the two
contacts where neither facet separately has the required slope and offset. -/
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


open Oct.Proximity Oct.Model Oct.Switch Oct.LocalBound Oct.GridProof
variable {i j v w : Grid} {C U : Finset Grid}



def tilted (v : Pair) : Alg :=
  let q' : Alg := (-1,1)
  prod (sint 8) (v.1 + prod q' v.2) + (prod q' v.1 + v.2)

def rise (u v : Pair) (cost : Alg) : Bool :=
  side (tilted v) && between (prod (sint 9) cost) (tilted u)

def beam (u v : Pair) (cost : Alg) : Bool :=
  ((supp u).zip (supp v)).any (fun e => side e.2 && between cost e.1) || rise u v cost

theorem extended_facet {u v : Pair} {a b : Alg} (m : (a,b) ∈ (supp u).zip (supp v)) (n : ℕ) :
    a + prod (sint n) b ∈ supp (u+timesV (sint n) v) := by
  have eq : supp (u+timesV (sint n) v) =
      ((supp u).zip (supp v)).map (fun e => e.1+prod (sint n) e.2) := by
    simp [supp,timesV,prod,sint,Prod.ext_iff]
    ring_nf
    simp
  rw [eq]
  exact List.mem_map.mpr ⟨_,m,rfl⟩

theorem tilt_cap (u : Pair) : val (tilted u) ≤ 9*N (readV u) := by
  have l := supp_sound u _ (show u.1+prod (-1,1) u.2 ∈ supp u by simp [supp])
  have r := supp_sound u _ (show prod (-1,1) u.1+u.2 ∈ supp u by simp [supp])
  rw [tilted,val_add,val_prod,val_int]
  norm_num;linarith only [l,r]

theorem beam_sound {u v : Pair} {cost : Alg} (b : beam u v cost) (n : ℕ) :
    val cost ≤ N (readV u + (n:ℝ) • readV v) := by
  rw [← show val (sint n)=(n:ℝ) by simp,← read_times,← read_add]
  simp only [beam,Bool.or_eq_true] at b
  rcases b with normal|slope
  · obtain ⟨⟨x,y⟩,m,h⟩ := List.any_eq_true.mp normal
    simp only [Bool.and_eq_true] at h
    have ll := between_sound h.2
    have step := side_sound h.1
    apply le_trans _ (supp_sound _ _ (extended_facet m n))
    rw [val_add,val_prod,val_int]
    exact ll.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) step))
  simp only [rise,Bool.and_eq_true] at slope
  have base := between_sound slope.2
  have up := side_sound slope.1
  have hi := tilt_cap (u+timesV (sint n) v)
  have formula : val (tilted (u+timesV (sint n) v)) = val (tilted u)+(n:ℝ)*val (tilted v) := by
    simp only [tilted,timesV,Prod.fst_add,Prod.snd_add,val_add,val_prod,val_int];push_cast;ring
  rw [val_prod,val_int] at base
  rw [formula] at hi
  push_cast at base
  linarith only [base,hi,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) up]

end Oct.Example
#print axioms Oct.Example.beam_sound
