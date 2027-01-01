import MarkedEquilibrium
import MotionChart
import MotionIntermediate

/-!
A continuous, constant-speed, pointwise shortest parametrization of an
optimal edge. The maximal trace construction runs in the abstract space.
There is no choice of a developed sheet at an intersection.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Filter
open scoped Topology
variable {X I : Type} [TopologicalSpace X]
  {n : ℕ} {S : Surface X I n} {x y : X} {γ : ℝ → X}

structure Chord (S : Surface X I n) (x y : X) (γ : ℝ → X) : Prop where
  pos : 0 < S.d x y
  start : γ 0 = x
  finish : γ 1 = y
  cont : ContinuousOn γ (Set.Icc (0:ℝ) 1)
  along : ∀ t ∈ Set.Icc (0:ℝ) 1, S.On x y (γ t)
  at_t : ∀ t ∈ Set.Icc (0:ℝ) 1, S.d x (γ t) = t*S.d x y
  line : ∀ t ∈ Set.Icc (0:ℝ) 1, S.p (γ t) = mix t (S.p x) (S.p y)

theorem Chord.inner (h : Chord S x y γ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    0 < S.d x (γ t) ∧ 0 < S.d (γ t) y := by
  have k := h.at_t t ⟨ht.1.le,ht.2.le⟩
  have e := h.along t ⟨ht.1.le,ht.2.le⟩
  unfold Surface.On at e
  exact ⟨(mul_pos ht.1 h.pos).trans_eq k.symm,
    by linarith only [e,k,mul_lt_mul_of_pos_right ht.2 h.pos]⟩

theorem Chord.unlabelled (h : Chord S x y γ) (c : S.Clear x y)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : S.Interior (γ t) := by
  intro i eq
  have k := h.inner ht
  have w := h.along t ⟨ht.1.le,ht.2.le⟩
  rw [eq] at w
  rcases c i w with e|e
  · exact k.1.ne' ((S.zero _ _).mpr (eq.trans e).symm)
  · exact k.2.ne' ((S.zero _ _).mpr (eq.trans e))

theorem near_in_radius [CompactSpace X] (S : Surface X I n) {x : X} {P : X → Prop}
    (h : ∀ᶠ u in 𝓝 x, P u) : ∃ r : ℝ, 0 < r ∧ ∀ u, S.d x u < r → P u := by
  have near : ∀ᶠ z in 𝓝 (x,x), P z.1 := (continuous_fst.tendsto _).eventually h
  obtain ⟨r,hr,q⟩ := radius_of_near (P:=fun z => P z.1) (S.continuous x) (S.nonneg _)
    (fun _ => (S.zero _ _).mp) near
  exact ⟨_,hr,fun u k => q u x k (by rw [S.diag];exact hr)⟩

theorem trace_two (S : Surface X I n) (x y : X) : ∃ C, S.Trace x y C := by
  have on : ∀ v ∈ ({x,y}:Set X), S.On x y v := by
    rintro v (rfl|k)
    · unfold Surface.On;rw [S.diag,zero_add]
    · rw [Set.mem_singleton_iff.mp k];unfold Surface.On;rw [S.diag,add_zero]
  have along : ∀ v ∈ ({x,y}:Set X), ∀ u ∈ ({x,y}:Set X), S.Compatible x v u := by
    have k : S.Compatible x x y := by simp [Surface.Compatible,S.diag,abs_of_nonneg (S.nonneg _ _)]
    intro v hv u hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv hu
    rcases hv with rfl|rfl <;> rcases hu with rfl|rfl
    · exact S.compat_refl _ _
    · exact k
    · exact S.compat_rev k
    · exact S.compat_refl _ _
  obtain ⟨C,_,t⟩ := S.trace_exists (Set.mem_insert _ _) (by simp) on along
  exact ⟨C,t⟩

theorem chord_exists [CompactSpace X] (S : Surface X I n) (pos : 0 < S.d x y)
    (st : S.Straight x y) : ∃ γ, Chord S x y γ := by
  obtain ⟨C,k⟩ := trace_two S x y
  have pick (t : ℝ) : ∃ z, z ∈ C ∧ (t ∈ Set.Icc (0:ℝ) 1 → S.d x z = t*S.d x y) := by
    by_cases h : t ∈ Set.Icc (0:ℝ) 1
    · obtain ⟨z,hz,eq⟩ := k.onto _ (mul_nonneg h.1 pos.le) (mul_le_of_le_one_left pos.le h.2)
      exact ⟨z,hz,fun _ => eq⟩
    · exact ⟨x,k.left,fun g => (h g).elim⟩
  choose γ sel using pick
  have at_t := fun (t : ℝ) => (sel t).2
  have on := fun t => k.onLine _ (sel t).1
  refine ⟨γ,pos,?_,?_,?_,fun t _ => on t,at_t,?_⟩
  · exact (S.zero _ _).mp ((at_t 0 ⟨le_rfl,zero_le_one⟩).trans (zero_mul _)) |>.symm
  · exact k.injective (sel 1).1 k.right ((at_t 1 ⟨zero_le_one,le_rfl⟩).trans (one_mul _))
  · intro t ht
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨r,hr,u⟩ := near_in_radius S (P:=fun z => z ∈ U) (x:=γ t) hU
    have cont : Continuous (fun b : ℝ => |t*S.d x y - b*S.d x y|) :=
      (continuous_const.sub (continuous_id.mul continuous_const)).abs
    have near : ∀ᶠ b in 𝓝 t, |t*S.d x y - b*S.d x y| < r :=
      (cont.continuousAt (x:=t)).eventually_lt continuousAt_const (by simpa using hr)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with b w hb
    apply u
    rw [k.along _ (sel t).1 _ (sel b).1,at_t t ht,at_t b hb]
    exact w
  · intro t ht
    have e := S.coordinate pos st (on t)
    rw [at_t _ ht,mul_div_cancel_right₀ _ pos.ne'] at e
    unfold mix
    rw [smul_sub] at e
    rw [sub_smul,one_smul]
    have a := sub_eq_iff_eq_add.mp e
    rw [a]
    abel

end Oct.Marked
