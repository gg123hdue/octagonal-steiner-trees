import MarkedEnter
import MarkedArc

/-!
Every chain point is an abstract barycentric point of a specific base
edge. Keeping the endpoint representatives exact makes the extension
over the complementary arms independent of all contact choices.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {F : Complex V} {p : V → Plane}
  {q a b z : V} {d : ℝ}

theorem Along.edge (p : V → Plane) (ne : a≠b) (nz : p a ≠ p b) :
    Along {{a,b}} p a b (dist (p a) (p b)) := by
  let d := dist (p a) (p b)
  have pos : 0 < d := dist_pos.mpr nz
  let T : Complex V := {{a,b}}
  let w := fun t => blend (dirac a) (dirac b) (t/d)
  have fa : a ∈ ({a,b}:Finset V) := by simp
  have fb : b ∈ ({a,b}:Finset V) := by simp
  have inc (t : ℝ) (h : t ∈ Set.Icc 0 d) : w t ∈ simplex {a,b} :=
    blend_simplex (dirac_mem fa) (dirac_mem fb)
      ⟨div_nonneg h.1 pos.le,(div_le_one pos).mpr h.2⟩
  let γ : ℝ → Point T := fun t =>
    if ht : t ∈ Set.Icc 0 d then ⟨w t,_,mem_singleton_self _,inc t ht⟩ else
    ⟨dirac a,_,mem_singleton_self _,dirac_mem fa⟩
  have at_t (t : ℝ) (h : t ∈ Set.Icc 0 d) : (γ t).val = w t := by unfold γ;rw [dite_eq_left h]
  have along (t : ℝ) (h : t ∈ Set.Icc 0 d) :
      develop T p (γ t) = line (p a) (p b) (t/d) := by
    rw [develop,at_t t h,← evaluate_subset p (in_vertices (mem_singleton_self _)) (inc _ h)]
    unfold w
    rw [evaluate_blend,vertex_eval p fa,vertex_eval p fb]
  change Along T p a b d
  refine ⟨γ,pos,?_,?_,?_,?_⟩
  · rw [at_t 0 ⟨le_rfl,pos.le⟩]
    funext k
    simp [w,blend]
  · rw [at_t d ⟨pos.le,le_rfl⟩]
    funext k
    simp [w,blend,div_self pos.ne']
  · intro x
    have h := singleton_simplex x.property
    have sum := h.2.2
    simp [ne] at sum
    have ht : 0 ≤ x.val b * d := mul_nonneg (h.1 _) pos.le
    have up : x.val b * d ≤ d := mul_le_of_le_one_left pos.le (by linarith [h.1 a])
    refine ⟨_,ht,up,Subtype.ext ?_⟩
    rw [at_t _ ⟨ht,up⟩]
    unfold w
    rw [mul_div_cancel_right₀ _ pos.ne']
    funext i
    by_cases ia : i=a
    · rw [ia]
      simp [blend,dirac,ne]
      linarith
    by_cases ib : i=b
    · simp [ib,blend,dirac,ne.symm]
    · simp [blend,dirac,ia,ib,h.2.1 i (by simp [ia,ib])]
  · intro s t hs st ht
    have S : s ∈ Set.Icc 0 d := ⟨hs,st.trans ht⟩
    have U : t ∈ Set.Icc 0 d := ⟨hs.trans st,ht⟩
    have m (r : ℝ) (k : r ∈ Set.Icc 0 d) : (γ r).val ∈ simplex {a,b} := by
      rw [at_t _ k];exact inc _ k
    have path := Route.one (face:=panel T) (dev:=develop T p) (x:=γ s) (y:=γ t)
      ⟨_,mem_singleton_self _⟩ (m s S) (m t U)
    rw [along s S,along t U,line_dist,← sub_div,abs_div,abs_of_nonpos (sub_nonpos.mpr st),
      abs_of_pos pos] at path
    change Route _ _ _ _ _ (_ / d * d) at path
    rw [div_mul_cancel₀ _ pos.ne',neg_sub] at path
    exact ⟨_,path⟩

theorem Fan.along (s : Fan p q F a b z d) : Along (trim F q) p a z d := by
  induction s with
  | @one a b k =>
    obtain ⟨qa,qb,ab⟩ := turn_ne p k
    have nz := (turn_ne (V:=Plane) id (x:=p q) (y:=p a) (z:=p b) k).2.2
    rw [trim,image_singleton,trim_edge qa qb]
    exact Along.edge p ab nz
  | @more F a b c z e k _ _ _ ih =>
    obtain ⟨qa,qb,ab⟩ := turn_ne p k
    have nz := (turn_ne (V:=Plane) id (x:=p q) (y:=p a) (z:=p b) k).2.2
    rw [trim,image_insert,trim_edge qa qb,← singleton_union]
    exact (Along.edge p ab nz).concat ih

theorem Fan.all_faces (s : Fan p q F a b z d) : ∀ t ∈ F, q ∈ t := by
  induction s with
  | one => simp [tri]
  | more _ _ _ _ ih =>
    intro t ht
    rcases mem_insert.mp ht with rfl|h
    · simp [tri]
    · exact ih t h

theorem Fan.solid (s : Fan p q F a b z d) : Solid F p := by
  let u := asPoint F ⟨q,s.head.labels.1⟩
  have j (x : Point F) : Joined (panel F) (develop F p) x u := by
    obtain ⟨t,ht,h⟩ := x.property
    exact (Route.one (face:=panel F) (dev:=develop F p) (x:=x) (y:=u)
      ⟨t,ht⟩ h (dirac_mem (s.all_faces _ ht))).joined
  exact fun x y => (j x).trans (j y).symm

end Oct.Marked
