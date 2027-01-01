import OctGridExact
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


/-- Signed variation with the order of endpoints taken before rounding. -/
def total (E : List (ℝ × ℝ)) (g : ℝ → ℝ) : ℝ :=
  (E.map fun e => g (max e.1 e.2) - g (min e.1 e.2)).sum

def tail (d x : ℝ) := max (Int.fract x-d) 0
def level (d x : ℝ) : ℝ := if d < Int.fract x then 1 else 0

theorem total_linear {E : List (ℝ × ℝ)} {g h w : ℝ → ℝ} {m : ℝ}
    (eq : ∀ e ∈ E, ∀ x, x=e.1 ∨ x=e.2 → g x = m*h x+w x) :
    total E g = m*total E h+total E w := by
  induction E with
  | nil => simp [total]
  | cons e E ih =>
    have a := eq e (List.mem_cons_self ..) (max e.1 e.2) (max_choice ..)
    have b := eq e (List.mem_cons_self ..) (min e.1 e.2) (min_choice ..)
    have c := ih (fun j hj => eq j (List.mem_cons_of_mem _ hj))
    simp only [total,List.map_cons,List.sum_cons] at c ⊢
    rw [a,b,c]
    ring

theorem total_zero {E : List (ℝ × ℝ)} {g : ℝ → ℝ}
    (eq : ∀ e ∈ E, ∀ x, x=e.1 ∨ x=e.2 → g x = 0) : total E g=0 := by
  induction E with
  | nil => simp [total]
  | cons e E ih =>
    have a := eq e (List.mem_cons_self ..) (max e.1 e.2) (max_choice ..)
    have b := eq e (List.mem_cons_self ..) (min e.1 e.2) (min_choice ..)
    have c := ih (fun j hj => eq j (List.mem_cons_of_mem _ hj))
    simp only [total,List.map_cons,List.sum_cons] at c ⊢
    rw [a,b,c];ring

/-- Finite averaging over one period, with no general-position restriction. -/
theorem level_mean (E : List (ℝ × ℝ)) (U : Finset ℝ) {b : ℝ}
    (lo : 0 ≤ b) (hi : b < 1)
    (inside : ∀ t ∈ U, b < t ∧ t < 1)
    (covers : ∀ e ∈ E, ∀ x, x=e.1 ∨ x=e.2 → b < Int.fract x → Int.fract x ∈ U) :
    ∃ u, b ≤ u ∧ u < 1 ∧ (1-b)*total E (level u) ≤ total E (tail b) := by
  induction U using Finset.strongInductionOn generalizing b with
  | _ U ih =>
    by_cases non : U.Nonempty
    · obtain ⟨c,mem,first⟩ := Finset.exists_min_image U id non
      obtain ⟨bc,c1⟩ := inside c mem
      have smaller : U.filter (c < ·) ⊂ U :=
        (ssubset_iff_of_subset (filter_subset ..)).mpr ⟨c,mem,by simp⟩
      obtain ⟨u,cu,u1,sub⟩ := ih _ smaller (lo.trans bc.le) c1
        (fun a ma => ⟨(mem_filter.mp ma).2,(inside a (mem_filter.mp ma).1).2⟩)
        (fun e he x hx le => mem_filter.mpr ⟨covers e he x hx (bc.trans le),le⟩)
      have add : total E (tail b) = (c-b)*total E (level b)+total E (tail c) := by
        apply total_linear
        intro e he x hx
        by_cases h : b < Int.fract x
        · have cl : c ≤ Int.fract x := first _ (covers e he x hx h)
          unfold tail level
          rw [max_eq_left (sub_nonneg.mpr h.le),max_eq_left (sub_nonneg.mpr cl),ite_eq_left h]
          ring
        unfold tail level
        rw [max_eq_right (by linarith),ite_eq_right h,max_eq_right (by linarith)]
        ring
      rcases le_total (total E (level b)) (total E (level u)) with ord|ord
      · exact ⟨b,le_rfl,hi,by linarith only [sub,add,mul_le_mul_of_nonneg_left ord (sub_nonneg.mpr c1.le)]⟩
      exact ⟨u,bc.le.trans cu,u1,by linarith only [sub,add,mul_le_mul_of_nonneg_left ord (sub_nonneg.mpr bc.le)]⟩
    have h (e) (he : e ∈ E) (x : ℝ) (hx : x=e.1 ∨ x=e.2) : Int.fract x ≤ b :=
      le_of_not_gt fun bad => non ⟨_,covers e he x hx bad⟩
    have no : total E (level b)=0 := total_zero (fun e he x hx => ite_eq_right (not_lt.mpr (h e he x hx)))
    have stop : total E (tail b)=0 := total_zero (fun e he x hx =>
      max_eq_right (sub_nonpos.mpr (h e he x hx)))
    exact ⟨b,le_rfl,hi,by simp [no,stop]⟩

end Oct.GridProof.Fine
