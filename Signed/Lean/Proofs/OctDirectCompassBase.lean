import OctDirectLocal
import OctPlane
import OctLatticeCompass

/-! The secondary length as a cost on plane networks, with its exact equality locus. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Lattice Marked
local notation "V" => (ℝ × ℝ)
variable {x y z : Plane} {L : List (Plane × Plane)}

def chord (x y : Plane) := Eucl (x.pt-y.pt)

theorem chord_travel : Travel chord := by
  constructor
  · intro x; simp [chord,Eucl,dot]
  · intro x y
    rw [chord,chord,← neg_sub y.pt x.pt]
    simp only [Eucl,dot,Prod.fst_neg,Prod.snd_neg,neg_mul_neg]
  · exact fun x y => Eucl_nonneg _
  intro x y z
  simpa only [chord,sub_add_sub_cancel] using Arbor.Skeleton.eucl_triangle (x.pt-y.pt) (y.pt-z.pt)

theorem chord_le_dist (x y : Plane) : chord x y ≤ dist x y := Eucl_le_N _

theorem weight_chord_le (L : List (Plane × Plane)) : weight chord L ≤ weight dist L := by
  induction L with
  | nil => exact le_rfl
  | cons e L ih => rw [weight_cons,weight_cons];exact add_le_add (chord_le_dist ..) ih

theorem chord_of_weight_eq (eq : weight chord L = weight dist L) (he : (x,y) ∈ L) :
    chord x y = dist x y := by
  induction L with
  | nil => contradiction
  | cons e L ih =>
    rw [weight_cons,weight_cons] at eq
    have low := chord_le_dist e.1 e.2
    have low' := weight_chord_le L
    rcases List.mem_cons.mp he with rfl|m
    · dsimp only at low eq;linarith
    exact ih (by linarith) m

theorem weight_eq_of_chords (good : ∀ x y, (x,y) ∈ L → chord x y = dist x y) :
    weight chord L = weight dist L := by
  unfold weight;apply congrArg List.sum;apply List.map_congr_left
  rintro ⟨x,y⟩ h;exact good _ _ h

theorem Eucl_eq_N_of_axis {v : V} (h : v.1 = 0 ∨ v.2 = 0 ∨ |v.1| = |v.2|) :
    Eucl v = N v := by
  have s : Eucl v ^ 2 = N v ^ 2 := by
    rw [Eucl_sq,N,sqLen]
    rcases h with a|a|a
    · simp [a]
    · simp [a]
    rw [a,max_self,min_self,← one_add_mul,one_add_q,mul_pow,r_sq,sq_abs]
    linarith [congrArg (fun b : ℝ => b^2) a,sq_abs v.1,sq_abs v.2]
  nlinarith only [s,Eucl_nonneg v,N_nonneg v]

private theorem ray {v : V} (eq : Eucl v = N v) : ∃ i < 8, v = N v • compass i := by
  have alt : v.1 = 0 ∨ v.2 = 0 ∨ |v.1| = |v.2| := by
    by_contra! h
    exact (Eucl_lt_N h.1 h.2.1 h.2.2).ne eq
  rcases alt with a|a|a
  · rcases le_total 0 v.2 with b|b
    · exact ⟨2,by decide,by ext <;> simp [N,compass,a,abs_of_nonneg b,b]⟩
    exact ⟨6,by decide,by ext <;> simp [N,compass,a,abs_of_nonpos b,b]⟩
  · rcases le_total 0 v.1 with b|b
    · exact ⟨0,by decide,by ext <;> simp [N,compass,a,abs_of_nonneg b,b]⟩
    exact ⟨4,by decide,by ext <;> simp [N,compass,a,abs_of_nonpos b,b]⟩
  have k : N v * u = |v.1| := by
    rw [N,← a,max_self,min_self,← one_add_mul,one_add_q,mul_right_comm,ru,one_mul]
  rcases le_total 0 v.1 with hx|hx <;> rcases le_total 0 v.2 with hy|hy
  · exact ⟨1,by decide,by ext <;> simp [compass,abs_of_nonneg hx,abs_of_nonneg hy] at * <;> linarith⟩
  · exact ⟨7,by decide,by ext <;> simp [compass,abs_of_nonneg hx,abs_of_nonpos hy] at * <;> linarith⟩
  · exact ⟨3,by decide,by ext <;> simp [compass,abs_of_nonpos hx,abs_of_nonneg hy] at * <;> linarith⟩
  exact ⟨5,by decide,by ext <;> simp [compass,abs_of_nonpos hx,abs_of_nonpos hy] at * <;> linarith⟩

theorem compass_of_chord (_ne : x ≠ y) (eq : chord x y = dist x y) :
    ∃ i < 8, y.pt-x.pt = dist x y • compass i := by
  rw [chord_travel.sym,dist_comm] at eq
  rw [dist_comm]
  exact ray eq

theorem compass_of_weight (eq : weight chord L = weight dist L) (he : (x,y) ∈ L)
    (ne : x ≠ y) : ∃ i < 8, y.pt-x.pt = dist x y • compass i :=
  compass_of_chord ne (chord_of_weight_eq eq he)

private theorem aligned (x y : V) (eq : Eucl (x+y) = Eucl x + Eucl y) :
    Eucl (x+y) • x = Eucl x • (x+y) := by
  have pair : dot x y = Eucl x * Eucl y := by
    have z := Eucl_sq (x+y)
    rw [eq,add_sq,Eucl_sq,Eucl_sq] at z
    simp only [sqLen,Prod.fst_add,Prod.snd_add] at z
    unfold dot
    linarith only [z]
  have zero : sqLen (Eucl y • x - Eucl x • y) = 0 := by
    calc
      _ = Eucl y ^ 2 * sqLen x + Eucl x ^ 2 * sqLen y -
          2 * Eucl x * Eucl y * dot x y := by simp [sqLen,dot];ring
      _ = 0 := by rw [pair,← Eucl_sq x,← Eucl_sq y];ring
  have k : Eucl y • x - Eucl x • y = 0 := by
    unfold sqLen at zero
    apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> nlinarith only [zero,
      sq_nonneg (Eucl y • x - Eucl x • y).1,sq_nonneg (Eucl y • x - Eucl x • y).2]
  rw [eq,add_smul,smul_add,sub_eq_zero.mp k]

theorem chord_between (tri : dist x z = dist x y + dist y z) (eq : chord x z = dist x z) :
    chord x y = dist x y ∧ chord y z = dist y z ∧
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y.pt-x.pt = t • (z.pt-x.pt) := by
  have lo := chord_le_dist x y
  have hi := chord_le_dist y z
  have b := chord_travel.tri x y z
  have e : chord x y = dist x y := by linarith
  have g : chord y z = dist y z := by linarith
  refine ⟨e,g,?_⟩
  by_cases same : x = z
  · subst z
    rw [dist_self,dist_comm y x] at tri
    have xy := dist_eq_zero.mp (show dist x y = 0 by linarith)
    subst y
    exact ⟨0,le_rfl,zero_le_one,by simp⟩
  have pos := dist_pos.mpr same
  have k := aligned (y.pt-x.pt) (z.pt-y.pt) (by
    rw [add_comm,sub_add_sub_cancel]
    change chord z x = chord y x + chord z y
    rw [chord_travel.sym z,chord_travel.sym y,chord_travel.sym z,eq,e,g,tri])
  rw [add_comm,sub_add_sub_cancel] at k
  change chord z x • (y.pt-x.pt) = chord y x • (z.pt-x.pt) at k
  rw [chord_travel.sym z,chord_travel.sym y,eq,e] at k
  refine ⟨dist x y / dist x z,div_nonneg dist_nonneg pos.le,
    (div_le_one pos).mpr (by linarith [dist_nonneg (x:=y) (y:=z)]),?_⟩
  rw [div_eq_inv_mul,mul_smul,← k,inv_smul_smul₀ pos.ne']

end Oct.Direct
