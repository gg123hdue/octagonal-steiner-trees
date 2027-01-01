import OctLatticeForces
import Mathlib.Logic.Relation

/-!
Propagation of the support parameter through connected pure branch networks.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

def signed (b : Bool) (w : ℝ × ℝ) := if b then w else -w

@[simp] theorem signed_signed (b : Bool) (w : ℝ × ℝ) :
    signed b (signed b w) = w := by cases b <;> simp [signed]

@[simp] theorem signed_flip (b : Bool) (w : ℝ × ℝ) :
    signed (!b) w = -signed b w := by cases b <;> simp [signed]

@[simp] theorem N_signed (b : Bool) (w : ℝ × ℝ) :
    N (signed b w) = N w := by cases b <;> simp [signed]

theorem signed_inj {b : Bool} {x y : ℝ × ℝ} (h : signed b x = signed b y) : x = y := by
  simpa using congrArg (signed b) h

theorem Supports.signed {v f : ℝ × ℝ} (h : Supports v f) (b : Bool) :
    Supports (signed b v) (signed b f) := by
  cases b
  · exact h.neg
  · exact h

def direction (b : Bool) (i : Fin 3) : ℕ :=
  if b then 3*i.val else (3*i.val+4)%8

theorem direction_mem (b : Bool) (i : Fin 3) :
    direction b i ∈ [0,2,3,4,6,7] := by
  cases b <;> fin_cases i <;> decide

theorem direction_lt (b : Bool) (i : Fin 3) : direction b i < 8 := by
  cases b <;> fin_cases i <;> decide

theorem force_direction (t : ℝ) (b : Bool) (i : Fin 3) :
    (Bridge.support r t (direction b i)).val = signed b (force t i) := by
  cases b <;> fin_cases i <;> apply Prod.ext <;>
    norm_num [direction,force,signed,Bridge.support,Bridge.Pt.val,Bridge.Pt.plus,Bridge.Pt.rev,q] <;> ring

private theorem pure_ne_neg (i j : Fin 3) : pureRay i ≠ -pureRay j := by
  fin_cases i <;> fin_cases j <;> simp [pureRay,u_pos.ne',u_lt.ne] <;>
    intro he <;> linarith [u_pos,u_lt]

private theorem pure_inj {i j : Fin 3} (h : pureRay i = pureRay j) : i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | simp [pureRay,u_pos.ne',u_pos.ne] at h

theorem opposite_identifies {l m : ℝ} {a b : Bool} {i j : Fin 3}
    (hl : 0 < l) (hm : 0 < m)
    (h : l • signed a (pureRay i) = -(m • signed b (pureRay j))) :
    a = !b ∧ i = j := by
  have hy : l = m := by
    simpa only [N_neg,N_smul,N_signed,pure_unit,abs_of_pos hm,abs_of_pos hl,mul_one] using congrArg N h
  subst m
  rw [← smul_neg] at h
  have hd : signed a (pureRay i) = -signed b (pureRay j) := by
    apply Prod.ext
    · apply mul_left_cancel₀ hl.ne'
      exact congrArg Prod.fst h
    · apply mul_left_cancel₀ hl.ne'
      exact congrArg Prod.snd h
  have hg : a = !b := by
    by_contra hg
    have he : a = b := by cases a <;> cases b <;> simp_all
    subst a
    exact pure_ne_neg i j (signed_inj (b:=b) (by cases b <;> simpa [signed] using hd))
  rw [hg,signed_flip,neg_inj] at hd
  exact ⟨hg,pure_inj (signed_inj hd)⟩

/-- The three supports may be chosen arbitrarily within the octagonal
subdifferentials, subject to the actual vector equilibrium at the branch. -/
theorem local_parameter {D F : Fin 3 → ℝ × ℝ} {b : Bool}
    (shape : ∀ i, ∃ l : ℝ, 0 < l ∧ D i = l • signed b (pureRay i))
    (equil : F 0 + F 1 + F 2 = 0) (sup : ∀ i, Supports (D i) (F i)) :
    ∃ t, (q^2 ≤ t ∧ t ≤ q) ∧ ∀ i, F i = signed b (force t i) := by
  have hb : Balanced (fun i => signed b (F i)) := by
    constructor
    · intro i
      obtain ⟨l,hl,he⟩ := shape i
      have hh := sup i
      rw [he] at hh
      simpa only [signed_signed] using (Supports.unscale hl hh).signed b
    · cases b
      · change -F 0 + -F 1 + -F 2 = 0
        rw [← neg_add,← neg_add,equil,neg_zero]
      · exact equil
  obtain ⟨t,ht,he⟩ := hb.classify
  exact ⟨t,ht,fun i => signed_inj (b:=b) (by rw [signed_signed]; exact congrFun he i)⟩

/-- The branch graph need only be connected. Adjacency gives one common
edge, with its two geometric displacements and its two forces opposite.
The matching of the local colour indices is deduced, not an assumption. -/
theorem global_parameter {ι : Type*} (E : ι → ι → Prop) (root : ι)
    (b : ι → Bool) (D F : ι → Fin 3 → ℝ × ℝ)
    (shape : ∀ v i, ∃ l : ℝ, 0 < l ∧ D v i = l • signed (b v) (pureRay i))
    (equil : ∀ v, F v 0 + F v 1 + F v 2 = 0)
    (sup : ∀ v i, Supports (D v i) (F v i))
    (connected : ∀ v, Relation.ReflTransGen E root v)
    (share : ∀ v w, E v w → ∃ i j, D v i = -D w j ∧ F v i = -F w j) :
    ∃! t, (q^2 ≤ t ∧ t ≤ q) ∧ ∀ v i, F v i = signed (b v) (force t i) := by
  have aux (v : ι) := local_parameter (shape v) (equil v) (sup v)
  obtain ⟨t,ht,hr⟩ := aux root
  refine ⟨t,⟨ht,?_⟩,?_⟩
  · intro v
    induction connected v with
    | refl => exact hr
    | @tail x y _ hxy ih =>
      obtain ⟨s,_,hg⟩ := aux y
      obtain ⟨i,j,hd,hf⟩ := share x y hxy
      obtain ⟨l,hl,ha⟩ := shape x i
      obtain ⟨m,hm,hb⟩ := shape y j
      rw [ha,hb] at hd
      obtain ⟨hc,rfl⟩ := opposite_identifies hl hm hd
      rw [ih i,hg i,hc,signed_flip,neg_inj] at hf
      rw [force_injective i (signed_inj hf)]
      exact hg
  · rintro s ⟨_,hs⟩
    exact force_injective 0 (signed_inj ((hs root 0).symm.trans (hr 0)))

end
end Oct.Lattice
