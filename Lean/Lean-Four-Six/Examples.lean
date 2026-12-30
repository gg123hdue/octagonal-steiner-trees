import Sites
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]


/-- The four-point example scaled by 14. -/
def example₄ : Nat → Pt
  | 0 => ⟨⟨-1,5⟩, ⟨1,9⟩⟩
  | 1 => ⟨⟨-4,-1⟩, ⟨2,4⟩⟩
  | 2 => ⟨⟨1,-5⟩, ⟨1,-5⟩⟩
  | 3 => ⟨⟨4,1⟩, ⟨0,0⟩⟩
  | 4 => ⟨⟨0,0⟩, ⟨2,4⟩⟩
  | _ => ⟨⟨0,0⟩, ⟨0,0⟩⟩

/-- Six sites scaled by 2, followed by the four junctions in path order. -/
def example₆ : Nat → Pt
  | 0 => ⟨⟨0,-1⟩, ⟨0,1⟩⟩
  | 1 => ⟨⟨0,0⟩, ⟨-2,0⟩⟩
  | 2 => ⟨⟨1,1⟩, ⟨1,0⟩⟩
  | 3 => ⟨⟨1,2⟩, ⟨-1,-1⟩⟩
  | 4 => ⟨⟨2,3⟩, ⟨2,-1⟩⟩
  | 5 => ⟨⟨2,4⟩, ⟨0,-2⟩⟩
  | 6 => ⟨⟨0,0⟩, ⟨0,0⟩⟩
  | 7 => ⟨⟨1,1⟩, ⟨0,0⟩⟩
  | 8 => ⟨⟨1,2⟩, ⟨0,-1⟩⟩
  | _ => ⟨⟨2,3⟩, ⟨0,-1⟩⟩

def X₄ (r : R) (i : Nat) := castSite r (example₄ i)
def X₆ (r : R) (i : Nat) := castSite r (example₆ i)
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def Separated (r : R) (n : Nat) (X : Nat → Site R) (d : R) : Prop :=
  ∀ i j : Nat, i<n → j<n → i≠j → ∀ l, Arm r (X i) (X j) l → d ≤ l
def UnitPath (r : R) (n : Nat) (X : Nat → Site R) (d : R) : Prop :=
  ∀ i : Nat, i+1<n → Distance r (X i) (X (i+1)) d

def separatedPath (X : Nat → Pt) (n : Nat) (d : Q) :=
  (List.range n).all (fun i => (List.range n).all (fun j =>
      (decide (i = j) || hits (X i) (X j) d) &&
      (decide (i+1 ≠ j) || exactEdge (X i) (X j) d)))

theorem path_length (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (n : Nat) (X : Nat → Pt) (d : Q) (ok : separatedPath X n d = true) :
    Separated r n (fun i => castSite r (X i)) (value r d) ∧
    UnitPath r n (fun i => castSite r (X i)) (value r d) := by
  simp only [separatedPath, List.all_eq_true, List.mem_range,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  constructor
  · intro i j hi hj hn l ha
    obtain ⟨u,hu⟩ := hits_lower r hr hp _ _ _ ((ok i hi j hj).1.resolve_left hn)
    have h := ha u
    change Dir r _ _ u.val ≤ l at h
    exact le_trans hu h
  · intro i hi
    exact exact_distance r hr hp _ _ _ ((ok i (by omega) (i+1) hi).2.resolve_left (by simp))


theorem example₄_witness (r : R) (hr : r*r=2) (hp : 0 < r) :
    Separated r 4 (X₄ r) 14 ∧ UnitPath r 4 (X₄ r) 14 ∧
    Distance r (X₄ r 0) (X₄ r 4) (10-r) ∧
    Distance r (X₄ r 1) (X₄ r 4) (4+r) ∧
    Distance r (X₄ r 2) (X₄ r 5) (10-r) ∧
    Distance r (X₄ r 5) (X₄ r 3) (4+r) ∧
    Distance r (X₄ r 4) (X₄ r 5) (2+4*r) ∧
    (10-r)+(4+r)+(10-r)+(4+r)+(2+4*r) = 30+4*r := by
  have h0 : 0 ≤ r := by grind
  have h := path_length r hr h0 4 example₄ ⟨14,0⟩ (by decide +kernel)
  have hd : value r ⟨14,0⟩ = 14 := by simp only [value]; grind
  rw [hd] at h
  have h1 := exact_distance r hr h0 (example₄ 0) (example₄ 4) ⟨10,-1⟩ (by decide +kernel)
  rw [show value r ⟨10,-1⟩ = 10-r by simp only [value]; grind] at h1
  have h2 := exact_distance r hr h0 (example₄ 1) (example₄ 4) ⟨4,1⟩ (by decide +kernel)
  rw [show value r ⟨4,1⟩ = 4+r by simp only [value]; grind] at h2
  have h3 := exact_distance r hr h0 (example₄ 2) (example₄ 5) ⟨10,-1⟩ (by decide +kernel)
  rw [show value r ⟨10,-1⟩ = 10-r by simp only [value]; grind] at h3
  have h4 := exact_distance r hr h0 (example₄ 5) (example₄ 3) ⟨4,1⟩ (by decide +kernel)
  rw [show value r ⟨4,1⟩ = 4+r by simp only [value]; grind] at h4
  have h5 := exact_distance r hr h0 (example₄ 4) (example₄ 5) ⟨2,4⟩ (by decide +kernel)
  rw [show value r ⟨2,4⟩ = 2+4*r by simp only [value]; grind] at h5
  exact ⟨h.1,h.2,h1,h2,h3,h4,h5,by grind⟩

theorem example₆_witness (r : R) (hr : r*r=2) (hp : 0 < r) :
    Separated r 6 (X₆ r) 4 ∧ UnitPath r 6 (X₆ r) 4 ∧
    Distance r (X₆ r 0) (X₆ r 6) (2) ∧
    Distance r (X₆ r 1) (X₆ r 6) (2) ∧
    Distance r (X₆ r 2) (X₆ r 7) (1) ∧
    Distance r (X₆ r 3) (X₆ r 8) (1) ∧
    Distance r (X₆ r 4) (X₆ r 9) (2) ∧
    Distance r (X₆ r 5) (X₆ r 9) (2) ∧
    Distance r (X₆ r 6) (X₆ r 7) (1+r) ∧
    Distance r (X₆ r 7) (X₆ r 8) (2) ∧
    Distance r (X₆ r 8) (X₆ r 9) (1+r) ∧
    (2)+(2)+(1)+(1)+(2)+(2)+(1+r)+(2)+(1+r) = 14+2*r := by
  have h0 : 0 ≤ r := by grind
  have h := path_length r hr h0 6 example₆ ⟨4,0⟩ (by decide +kernel)
  have hd : value r ⟨4,0⟩ = 4 := by simp only [value]; grind
  rw [hd] at h
  have h1 := exact_distance r hr h0 (example₆ 0) (example₆ 6) ⟨2,0⟩ (by decide +kernel)
  rw [show value r ⟨2,0⟩ = 2 by simp only [value]; grind] at h1
  have h2 := exact_distance r hr h0 (example₆ 1) (example₆ 6) ⟨2,0⟩ (by decide +kernel)
  rw [show value r ⟨2,0⟩ = 2 by simp only [value]; grind] at h2
  have h3 := exact_distance r hr h0 (example₆ 2) (example₆ 7) ⟨1,0⟩ (by decide +kernel)
  rw [show value r ⟨1,0⟩ = 1 by simp only [value]; grind] at h3
  have h4 := exact_distance r hr h0 (example₆ 3) (example₆ 8) ⟨1,0⟩ (by decide +kernel)
  rw [show value r ⟨1,0⟩ = 1 by simp only [value]; grind] at h4
  have h5 := exact_distance r hr h0 (example₆ 4) (example₆ 9) ⟨2,0⟩ (by decide +kernel)
  rw [show value r ⟨2,0⟩ = 2 by simp only [value]; grind] at h5
  have h6 := exact_distance r hr h0 (example₆ 5) (example₆ 9) ⟨2,0⟩ (by decide +kernel)
  rw [show value r ⟨2,0⟩ = 2 by simp only [value]; grind] at h6
  have h7 := exact_distance r hr h0 (example₆ 6) (example₆ 7) ⟨1,1⟩ (by decide +kernel)
  rw [show value r ⟨1,1⟩ = 1+r by simp only [value]; grind] at h7
  have h8 := exact_distance r hr h0 (example₆ 7) (example₆ 8) ⟨2,0⟩ (by decide +kernel)
  rw [show value r ⟨2,0⟩ = 2 by simp only [value]; grind] at h8
  have h9 := exact_distance r hr h0 (example₆ 8) (example₆ 9) ⟨1,1⟩ (by decide +kernel)
  rw [show value r ⟨1,1⟩ = 1+r by simp only [value]; grind] at h9
  exact ⟨h.1,h.2,h1,h2,h3,h4,h5,h6,h7,h8,h9,by grind⟩


theorem strict_constants (r : R) (hr : r*r=2) (hp : 0 < r) :
    21*(14+2*r)<(15+2*r)*20 ∧ 10*(14+2*r) = (7+r)*20 ∧
    21*(30+4*r) = (15+2*r)*42 ∧ 4*(14+2*r)<(2+r)*20 := by
  have hr1 : 1 < r := by
    apply Classical.byContradiction
    intro h
    have hh := mul_le_mul_of_nonneg_left (show r ≤ 1 by grind) (show 0 ≤ r by grind)
    grind
  have h2 := mul_lt_mul_of_pos_right hr1 hp
  have h3 := mul_lt_mul_of_pos_right (show r < 2 by grind) hp
  have low := sign_correct r hr (by grind) ⟨-7,5⟩ (by decide +kernel)
  simp only [value] at low
  grind

theorem strict_four_site (r : R) (hr : r*r=2) (hp : 0 < r)
    (X Y Z W P T : Site R) (A B C D E a b c d e f m : R)
    (hA : Arm r X P A) (hB : Arm r Y P B) (hC : Arm r Z T C)
    (hD : Arm r T W D) (hE : Arm r P T E)
    (ha : Distance r X Y a) (hb : Distance r X Z b) (hc : Distance r X W c)
    (hd : Distance r Y Z d) (he : Distance r Y W e) (hf : Distance r Z W f)
    (hm : 0 < m) (ht : SpanningLower m a b c d e f) :
    (7+r)*m < 10*(A+B+C+D+E) := by
  have h := four_site r hr hp X Y Z W P T A B C D E a b c d e f m
    hA hB hC hD hE ha hb hc hd he hf (by grind) ht
  have c := mul_lt_mul_of_pos_right (strict_constants r hr hp).1 hm
  grind

#print axioms strict_four_site
#print axioms example₄_witness
#print axioms example₆_witness

end Four
