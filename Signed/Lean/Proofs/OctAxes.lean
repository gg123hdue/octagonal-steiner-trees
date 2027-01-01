import Mathlib.Tactic.IntervalCases
import OctSide

/-! Pure systems. For a balanced triple any two unit rays are farther
apart than one, and no two are opposite. The eight-direction case then
reduces to three residues, with no estimates of Euclidean angles. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Select
open Oct.Lattice
local notation "V" => (ℝ × ℝ)
variable {x y z f g h : V} {T : V → V}

def Axial (x : V) : Prop := ∃ d : ℕ, d < 8 ∧ x = compass d

theorem Axial.mirror {x : V} (hx : Axial x) : Axial (Lattice.mirror x) := by
  obtain ⟨d,hd,rfl⟩ := hx
  refine ⟨(14-d)%8,by omega,?_⟩
  interval_cases d <;> norm_num [Lattice.mirror,compass]

theorem axial_of_east (ht : Move T) (hx : T x = (1,0)) : Axial x := by
  obtain ⟨k,e,hk,h⟩ := ht.frame
  have hx' : reflect e x = compass k := by
    have hin : Function.Injective (spin k) := by
      intro a b he
      have hu := congrArg (spin (8-k)) he
      simp only [←spin_sum,Nat.sub_add_cancel (show k ≤ 8 by omega),spin_eight] at hu
      exact hu
    apply hin
    rw [←h,hx,spin_compass hk hk, show (k+8-k)%8=0 by omega]; rfl
  have he : Axial (reflect e x) := ⟨_,hk,hx'⟩
  cases e
  · exact he
  · have hy := he.mirror
    simpa only [reflect,↓reduceIte,mirror_mirror] using hy

theorem axial_or_frame (s : Tri x y z f g h) : Axial x ∨ InFrame x y z := by
  obtain ⟨p,T,hp,ht,he⟩ := normalize_vector s.fst.unit
  rcases eq_or_lt_of_le hp.1 with h|h
  · exact .inl (axial_of_east ht (by simpa [←h,A] using he))
  · exact .inr (side_case s ht he h hp.2)

theorem Tri.distant (s : Tri x y z f g h) : 1 < N (x-y) := by
  have hn := s.fst.bounded (x-y)
  rw [dot_sub,s.fst.value] at hn
  linarith [s.narrow.2]

theorem Tri.no_opposite (s : Tri x y z f g h) : y ≠ -x := by
  intro e
  have h₁ := s.rotate.rotate.narrow.2
  have h₂ := s.rotate.rotate.flip.narrow.2
  rw [e,dot_neg] at h₂
  linarith

theorem neighbour (y : ℝ) (h : |y|=u) : N ((1,0)-(u,y)) < 1 := by
  have hu : u<1 := by unfold u; linarith [r_hi]
  have hl : 1-u ≤ u := by unfold u; linarith [r_lo]
  rw [N]
  simp only [Prod.fst_sub,Prod.snd_sub,zero_sub,abs_neg,h,abs_of_nonneg
    (sub_nonneg.mpr hu.le),max_eq_right hl,min_eq_left hl]
  nlinarith [q_lt]

def Allowed (d : ℕ) := d=2 ∨ d=3 ∨ d=5 ∨ d=6

theorem compass_allowed {y z f g h : V} (s : Tri (1,0) y z f g h)
    {d : ℕ} (hd : d<8) (hy : y = compass d) : Allowed d := by
  have hl := s.distant
  have hn := s.no_opposite
  subst y
  by_contra hbad
  unfold Allowed at hbad
  have h' : d=0 ∨ d=1 ∨ d=4 ∨ d=7 := by omega
  rcases h' with rfl|rfl|rfl|rfl
  · norm_num [compass] at hl
  · exact lt_asymm hl (neighbour u (abs_of_pos u_pos))
  · exact hn (by simp [compass])
  · exact lt_asymm hl (neighbour (-u) (by simp [abs_of_pos u_pos]))

def gap (i j : ℕ) := (j+8-i)%8

theorem Tri.gap {i j : ℕ} (s : Tri (compass i) (compass j) z f g h)
    (hi : i<8) (hj : j<8) : Allowed (gap i j) := by
  have e := s.moves (spin_move i)
  rw [spin_compass hi hi, show (i+8-i)%8=0 by omega] at e
  exact compass_allowed e (by unfold Select.gap;omega) (spin_compass hi hj)

set_option maxHeartbeats 1400000 in

theorem gap_fill {i j k : ℕ} (hi : i<8) (hj : j<8) (hk : k<8)
    (h₁ : Allowed (gap i j)) (h₂ : Allowed (gap j k)) (h₃ : Allowed (gap k i)) :
    ∃ l < 8, ({gap l i,gap l j,gap l k} : Set ℕ) = {0,3,6} := by
  unfold Allowed gap at h₁ h₂ h₃
  by_cases h : gap i j = 2 ∨ gap k j = 2
  · refine ⟨j,hj,?_⟩
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, gap]
    unfold gap at h
    omega
  by_cases g : gap i k = 2 ∨ gap j k = 2
  · refine ⟨k,hk,?_⟩
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, gap]
    unfold gap at g
    omega
  · refine ⟨i,hi,?_⟩
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, gap]
    unfold gap at h g
    omega

theorem Tri.frame (s : Tri x y z f g h) : InFrame x y z := by
  rcases axial_or_frame s with ⟨i,hi,rfl⟩|e
  · rcases axial_or_frame s.rotate with ⟨j,hj,rfl⟩|e
    · rcases axial_or_frame s.rotate.rotate with ⟨k,hk,rfl⟩|e
      · obtain ⟨l,hl,el⟩ := gap_fill hi hj hk (s.gap hi hj)
          (s.rotate.gap hj hk) (s.rotate.rotate.gap hk hi)
        refine ⟨spin l,0,spin_move l,le_rfl,zero_le_one,?_⟩
        have eq := congrArg (fun S : Set ℕ => compass '' S) el
        simp only [Set.image_insert_eq, Set.image_singleton, Oct.Select.gap] at eq
        rw [frame_set,spin_compass hl hi,spin_compass hl hj,spin_compass hl hk,eq]
        simp [compass,Motion.ray]
      · exact e.rotate
    · exact e.rotate.rotate
  · exact e

end Oct.Select
