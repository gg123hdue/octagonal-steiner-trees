import OctSoloExample
import OctExampleTube
import OctFineWire

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

open Oct.Fill.Loop Oct.GridProof.Fine

def extra (s : Bool) (j : ℕ) := if j == 10 && s then special else sample s j

def picks (s : Bool) : List (ℕ × ℕ) :=
  [(9,8),(8,7),(7,6),(5,5),(7,7),(6,6)] ++ if s then [(10,5)] else []

def matchesRod (s : Bool) (e m : ℕ × ℕ) :=
  below (sample s e.1 - extra (!s) m.1) (sint 320) &&
  below (sample s e.2 - extra (!s) m.2) (sint 320)

theorem matches_all (s : Bool) :
    allRods.all (fun e => (picks (!s)).any (matchesRod s e)) = true := by
  cases s <;> decide +kernel

theorem rod_link (s : Bool) {i j : ℕ} (h : (i,j) ∈ allRods) :
    Plane.chords.join (point16 (sample s i)) (point16 (sample s j)) ⊆ part (model s) := by
  rw [← model_eq,← model_eq]
  intro w u
  refine ⟨(_, _),?_,u⟩
  rw [coded_rods]
  exact List.mem_map.mpr ⟨(i,j),h,rfl⟩

theorem pin {x y : Plane} : Plane.chords.join x x ⊆ Plane.chords.join x y := by
  rintro _ ⟨t,_,rfl⟩
  exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [Plane.segmentMap]⟩

theorem to_start {x y z : Plane} (m : z ∈ Plane.chords.join x y) :
    Plane.chords.join z x ⊆ Plane.chords.join x y := by
  obtain ⟨u,⟨hu,hu'⟩,rfl⟩ := m
  rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
  refine ⟨(1-t)*u,⟨mul_nonneg (by linarith) hu,?_⟩,?_⟩
  · exact (mul_le_of_le_one_left hu (by linarith)).trans hu'
  apply Plane.ext
  ext <;> simp [Plane.segmentMap] <;> ring

theorem pick_link (s : Bool) (m : ℕ × ℕ) (h : m ∈ picks s) :
    Plane.chords.join (point16 (extra s m.1)) (point16 (extra s m.2)) ⊆ part (model s) := by
  rw [picks,List.mem_append] at h
  rcases h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [flip_join]; exact rod_link s (i:=8) (j:=9) (by decide)
    · rw [flip_join]; exact rod_link s (i:=7) (j:=8) (by decide)
    · rw [flip_join]; exact rod_link s (i:=6) (j:=7) (by decide)
    · exact pin.trans (rod_link s (i:=5) (j:=9) (by decide))
    · exact pin.trans (rod_link s (i:=7) (j:=8) (by decide))
    · exact pin.trans (rod_link s (i:=6) (j:=7) (by decide))
  cases s
  · simp at h
  simp at h
  subst m
  exact (to_start interior).trans (rod_link true (i:=5) (j:=9) (by decide))

theorem match_gap (v w : Pair) (e : below (v-w) (sint 320)) :
    dist (point16 v) (point16 w) ≤ 20 := by
  rw [gap16]
  have h := below_sound e
  rw [val_int] at h
  norm_num at h
  linarith only [h]

theorem reach (s : Bool) {z : Plane} (m : z ∈ part (model s)) :
    ∃ w ∈ part (model (!s)), dist z w ≤ 20 := by
  obtain ⟨e,he,u⟩ := m
  rw [coded_rods] at he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  change z ∈ Plane.chords.join ((model s).place (fid k.1)) ((model s).place (fid k.2)) at u
  rw [model_eq,model_eq] at u
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := u
  obtain ⟨v,hv,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp (matches_all s) k hk)
  have ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨_,pick_link _ v hv ⟨t,⟨ht,ht'⟩,rfl⟩,
    convex_pair _ _ _ _ (match_gap _ _ a) (match_gap _ _ b) ht ht'⟩

end Oct.One
#print axioms Oct.One.reach
