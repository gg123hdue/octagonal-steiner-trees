import OctFillLoopCode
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
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def unitPair (v : Pair) := above (sint 16) v && below v (sint 16)

def clamp (v w : Pair) :=
  [true,false].all fun e => (List.range 8).all fun i =>
    bad (cycle i (twisted e v)) || bad (cycle i (twisted e w))

theorem unit_dist {x y : Pair} (h : unitPair (x-y)) : dist (point16 x) (point16 y) = 1 := by
  rw [unitPair,Bool.and_eq_true] at h
  obtain ⟨l,r⟩ := h
  have same := le_antisymm (below_sound r) (above_sound l)
  rw [gap16,same,val_int];norm_num

theorem clamp_ok {v w : Pair} (pass : clamp v w) (hf : Move F)
    (ok : Triple (F ((1/16:ℝ) • readV v))) (ok' : Triple (F ((1/16:ℝ) • readV w))) : False := by
  obtain ⟨i,e,lo,rw'⟩ := hf.frame
  have check := List.all_eq_true.mp (List.all_eq_true.mp pass e (by cases e <;> simp)) i (List.mem_range.mpr lo)
  have reject (d : Pair) (no : bad (cycle i (twisted e d)))
      (wide : Triple (F ((1/16:ℝ) • readV d))) : False := by
    have fail := bad_ok no
    rw [cycle_ok lo,twisted_ok,← rw'] at fail
    rw [hf.scalar] at wide
    have pt := necessary wide
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at pt fail
    have charge : 0 < factor i := by unfold factor;split <;> norm_num
    rcases fail with x|y
    · exact (mul_nonneg charge.le (by linarith only [pt.1])).not_gt x
    have y' : 0 ≤ (F (readV d)).1+(F (readV d)).2 := by linarith only [pt.2]
    linarith only [mul_nonneg charge.le y',y]
  rw [Bool.or_eq_true] at check
  rcases check with one|two
  · exact reject _ one ok
  exact reject _ two ok'

def blockedBy (L : List Pair) (x y z : Pair) :=
  decide (y∈L) && decide (z∈L) && unitPair (x-y) && unitPair (x-z) && clamp (x-y) (x-z)

theorem stop {L : List Pair} {x y z : Pair} (hit : blockedBy L x y z)
    (marks : ∀ t∈L, point16 t ∈s)
    (level1 : ∀ a∈s, ∀ b∈s, dist a b = 1 → dist a b = level s a b)
    (hf : Move F)
    (try' : ∀ t∈s, t ≠ point16 x → dist t (point16 x) = level s t (point16 x) →
      ∃ d, F d=(point16 x).pt-t.pt ∧ Triple d) (mx : point16 x ∈ s) : False := by
  simp only [blockedBy,Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨⟨⟨⟨hy,hz⟩,one⟩,two⟩,locked⟩ := hit
  obtain ⟨G,mg,iv,right⟩ := hf.inverse
  apply clamp_ok locked mg
  all_goals
    have take (v : Pair) (m : v∈L) (ok : unitPair (x-v)) :
        Triple (G ((1/16:ℝ) • readV (x-v))) := by
      have d := unit_dist ok
      rw [dist_comm] at d
      obtain ⟨w,eq,test⟩ := try' _ (marks _ m) (dist_pos.mp (one_pos.trans_eq d.symm))
        (level1 _ (marks _ m) _ mx d)
      change F w=(1/16:ℝ) • readV x-(1/16:ℝ) • readV v at eq
      rw [← smul_sub,← read_sub] at eq
      rw [← eq,iv]
      exact test
    first | exact take _ hy one | exact take _ hz two


def fence (L : List Pair) : List Pair → List (ℕ×ℕ) → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, (i,j)::r => blockedBy L x (L[i]?.getD 0) (L[j]?.getD 0) && fence L xs r

theorem guards {m : List Pair} {R : List (ℕ×ℕ)} (L : List Pair) (test : fence L m R) :
    ∀ x ∈ m, ∃ y z, blockedBy L x y z := by
  induction m generalizing R with
  | nil => simp
  | cons u l ih =>
    cases R with
    | nil => simp [fence] at test
    | cons p r =>
      rw [fence,Bool.and_eq_true] at test
      intro x hx
      rcases List.mem_cons.mp hx with rfl|later
      · exact ⟨_,_,test.1⟩
      exact ih test.2 _ later

end Loop
end Oct.Fill
#print axioms Oct.Fill.Loop.stop
