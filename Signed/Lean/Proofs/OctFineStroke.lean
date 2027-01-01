import OctFineTour
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.GridProof.Fine
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch
variable {i j v w : Grid} {C U : Finset Grid}



open Metric


variable {X : Set Plane} {n : ℕ}

def Shade (C : Finset Grid) (Y : Set Plane) := ∀ x ∈ Y, ∃ i ∈ C, box x i

theorem Shade.grow {Y : Set Plane} (p : Shade C Y) (d : C ⊆ U) : Shade U Y :=
  fun x hx => by obtain ⟨i,h,u⟩ := p x hx;exact ⟨_,d h,u⟩

theorem stroke (H : tour X C) (mx : Plane.chords.join x y ⊆ X)
    (sx : box x i) (sy : box y j) (mi : i ∈ C) (lim : length i j < n) :
    ∃ U, tour X U ∧ C ⊆ U ∧ j ∈ U ∧ (U.card:ℝ) ≤ C.card+length i j ∧
      Shade U (Plane.chords.join x y) := by
  induction n generalizing C x i with
  | zero => have hi := length_nonneg i j;norm_num at lim;linarith
  | succ n ih =>
    by_cases e : i=j
    · subst i
      refine ⟨C,H,le_rfl,mi,le_add_of_nonneg_right (length_nonneg _ _),?_⟩
      rintro _ ⟨s,hs,rfl⟩
      exact ⟨_,mi,(whole sx sy).2 s hs⟩
    obtain ⟨c,k,D,adj,sk,lt⟩ := advance sx sy e
    have hit : Plane.segmentMap x y c ∈ X := mx ⟨c,D.1,rfl⟩
    have at_i := D.2 _ ⟨D.1.1, le_rfl⟩
    have next := walk H mi hit at_i sk adj
    have lt' : length k j < n := by rw [Nat.cast_succ] at lim;linarith
    obtain ⟨U,ok,sub,stop',cost,shade⟩ := ih next ((rest_inside D.1 x y).trans mx) sk
      (mem_insert_self k C) lt'
    have shr : C ⊆ U := (subset_insert ..).trans sub
    refine ⟨U,ok,shr,stop',?_,?_⟩
    · have cnt : ((insert k C).card:ℝ) ≤ C.card+1 := by exact_mod_cast card_insert_le k C
      linarith only [cnt,lt,cost]
    rintro _ ⟨s,⟨lo,hi⟩,rfl⟩
    rcases le_total s c with h|h
    · exact ⟨_,shr mi,D.2 _ ⟨lo,h⟩⟩
    apply shade
    rw [← rest_eq D.1]
    exact ⟨s,⟨h,hi⟩,rfl⟩

end Oct.GridProof.Fine
#print axioms Oct.GridProof.Fine.stroke
