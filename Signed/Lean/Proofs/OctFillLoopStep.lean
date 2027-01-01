import OctFillLoop

/-! A test of actual distances, including any shared site of the incoming
block. The certified step is 1/8. Convexity covers every smaller scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Fill
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.GridProof Oct.Proximity Oct.Model Oct.Switch

variable {F : V → V} {C U : Finset Grid} {i j : Grid}


namespace Loop
open Oct.Example
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000

def breach (V' : Pair) : Bool :=
  below (V'+raw 1) (sint 63) || below (V'+raw 2) (sint 63)

def relative (e : Bool) (i : ℕ) (v : Pair) :=
  timesV (if i%2=0 then sint 4 else sint 2) (cycle i (twisted e v))

def snag (v w : Pair) := [false,true].all fun e =>
  (List.range 8).all fun i => breach (relative e i v) || breach (relative e i w)

theorem breach_ok {e : Bool} {i : ℕ} (hi : i<8) {v : Pair} (ok : breach (relative e i v)) :
    ∃ w : Plane, w ∈ ({p₁,p₂} : Finset Plane) ∧
      N (spin i (reflect e ((1/16:ℝ) • readV v))+(1/8:ℝ) • w.pt) < 1 := by
  have m : Move (reflect e) := by cases e;exact .base;exact mirror_move
  have relate : readV (relative e i v)=(64:ℝ) • spin i (reflect e ((1/16:ℝ) • readV v)) := by
    rw [relative,read_times,cycle_ok hi,twisted_ok,m.scalar,(spin_move i).scalar]
    unfold factor
    split <;> rw [val_int] <;> norm_num <;> module
  have witness (k : ℕ) (mark : fid k∈({p₁,p₂} : Finset Plane)) (gate : below (relative e i v+raw k) (sint 63)) :
      ∃ w : Plane, w ∈ ({p₁,p₂} : Finset Plane) ∧
        N (spin i (reflect e ((1/16:ℝ) • readV v))+(1/8:ℝ) • w.pt) < 1 := by
    have h := below_sound gate
    rw [read_add,relate,raw_eq,val_int] at h
    rw [show (8:ℝ) • (fid k).pt = (64:ℝ) • ((1/8:ℝ) • (fid k).pt) by module,
       ← smul_add,N_smul,abs_of_pos (by norm_num)] at h
    exact ⟨_,mark,by norm_num at h;linarith only [h]⟩
  rw [breach,Bool.or_eq_true] at ok
  rcases ok with one|two
  · exact witness 1 (by simp [fid]) one
  exact witness 2 (by simp [fid]) two

theorem snag_ok {v w : Pair} (feat : Move F) (pass : snag v w) :
    ∃ t∈({p₁,p₂} : Finset Plane), N (F ((1/16:ℝ) • readV v)+(1/8:ℝ) • t.pt)<1 ∨
      N (F ((1/16:ℝ) • readV w)+(1/8:ℝ) • t.pt)<1 := by
  obtain ⟨i,e,lo,pose⟩ := feat.frame
  have row := List.all_eq_true.mp (List.all_eq_true.mp pass e (by cases e <;> simp)) i (List.mem_range.mpr lo)
  rw [Bool.or_eq_true] at row
  rcases row with left|right
  · obtain ⟨t,mt,test⟩ := breach_ok lo left
    exact ⟨_,mt,.inl (by rw [pose];exact test)⟩
  obtain ⟨t,mt,test⟩ := breach_ok lo right
  exact ⟨_,mt,.inr (by rw [pose];exact test)⟩

def spikes (L : List Pair) : List Pair → List (ℕ×ℕ) → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, (i,j)::r => snag (x-(L[i]?.getD 0)) (x-(L[j]?.getD 0)) && spikes L xs r

theorem spikes_ok {m : List Pair} {R : List (ℕ×ℕ)} (L : List Pair)
    (test : spikes L m R) (full : fence L m R) :
    ∀ x∈m, ∃ y∈L, ∃ z∈L, unitPair (x-y) ∧ unitPair (x-z) ∧ snag (x-y) (x-z) := by
  induction m generalizing R with
  | nil => simp
  | cons u l ih =>
    cases R with
    | nil => simp [spikes] at test
    | cons p r =>
      rw [spikes,Bool.and_eq_true] at test
      rw [fence,Bool.and_eq_true] at full
      have h := full.1
      simp only [blockedBy,Bool.and_eq_true,decide_eq_true_eq] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl|later
      · exact ⟨_,h.1.1.1.1,_,h.1.1.1.2,h.1.1.2,h.1.2,test.1⟩
      exact ih test.2 full.2 _ later

end Loop
end Oct.Fill
#print axioms Oct.Fill.Loop.spikes_ok
