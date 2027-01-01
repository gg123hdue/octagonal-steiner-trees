import OctLatticeNormalize
import OctLatticeSpokes

/-!
Propagation across marked triangles and a common canonical frame.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

/-- From a rooted edge one may reverse orientation, or move to either
edge of an incident triangle. The relation is purely combinatorial. -/
inductive Along {ι : Type*} (E : ι → ι → Prop) (i j : ι) : ι → ι → Prop
  | start : Along E i j i j
  | rev {x y} : Along E i j x y → Along E i j y x
  | across {x y z} : Along E i j x y → E x z → E y z → Along E i j x z

/-- A face-connected patch, with repeated planar developments allowed.
The three seed entries form one face. No coordinates enter this condition. -/
structure Patch {ι : Type*} (E : ι → ι → Prop) (i j k : ι) : Prop where
  first : E i j
  second : E i k
  third : E j k
  covers : ∀ x, ∃ y, E x y
  connected : ∀ x y, E x y → Along E i j x y

def OnGrid (a b v : ℝ × ℝ) : Prop :=
  ∃ z : ℤ × ℤ, indexPoint a b z.1 z.2 = v

theorem OnGrid.walk {a b v w : ℝ × ℝ} (hv : OnGrid a b v) (hw : Step a b w) :
    OnGrid a b (v+w) := by
  obtain ⟨z,hz⟩ := hv
  obtain ⟨i,j,_,he⟩ := hw.index
  exact ⟨(z.1+i,z.2+j), (index_add a b z.1 z.2 i j).trans (by rw [hz,he])⟩

theorem OnGrid.rev {a b v : ℝ × ℝ} (hv : OnGrid a b v) : OnGrid a b (-v) := by
  obtain ⟨z,hz⟩ := hv
  exact ⟨(-z.1,-z.2), (index_neg _ _ _ _).trans (by rw [hz])⟩

variable {ι : Type*} {E : ι → ι → Prop} {i j k x y : ι}

/-- The induction yields a grid location for the initial endpoint as well as
the direction of the edge. There is no assumption on the planar winding. -/
theorem Along.grid (h : Along E i j x y) {p : ι → ℝ × ℝ}
    (unit : ∀ v w, E v w → N (p w-p v) = 1)
    {a b : ℝ × ℝ} (ht : UnitTri a b) (hs : Step a b (p j-p i)) :
    OnGrid a b (p x-p i) ∧ Step a b (p y-p x) := by
  induction h with
  | start => exact ⟨⟨(0,0),by simp [indexPoint]⟩,hs⟩
  | @rev v w _ ih =>
    exact ⟨by simpa [add_comm] using ih.1.walk ih.2,by simpa using ih.2.neg⟩
  | @across v w z _ hv hw ih =>
    refine ⟨ih.1,ih.2.advance ht ⟨ih.2.unit ht,unit _ _ hv,?_⟩⟩
    rw [sub_sub_sub_cancel_right]
    exact unit _ _ hw

theorem Move.unspin {f : (ℝ × ℝ) → ℝ × ℝ} (hf : Move f) :
    ∃ (k : ℕ) (e sign : Bool), k < 4 ∧
       ∀ v, reflect e v = spin k (if sign then -(f v) else f v) := by
  obtain ⟨j,e,hj,h⟩ := hf.frame
  have hb (v : ℝ × ℝ) : reflect e v = spin (8-j) (f v) := by
    rw [h,← spin_sum,Nat.sub_add_cancel hj.le,spin_eight]
  by_cases h0 : j=0
  · subst j
    exact ⟨0,e,false,by decide,fun v => (h v).symm⟩
  by_cases h4 : 8-j < 4
  · exact ⟨8-j,e,false,h4,hb⟩
  · refine ⟨8-j-4,e,true,by omega,?_⟩
    intro v
    rw [hb,show 8-j=8-j-4+4 by omega, spin_sum,spin_four]
    have hn : 8-j-4+4-4=8-j-4 := by omega
    rw [hn]
    rfl

/-- A single global frame, with optional orientation reversal fixed once.
The same real parameter and rotation are used at every site. -/
structure Chart (E : ι → ι → Prop) (p : ι → ℝ × ℝ) (i : ι) where
  run : ℕ
  s : ℝ
  reversed : Bool
  idx : ι → ℤ × ℤ
  run_lt : run < 8
  mode : run < 4 ↔ s = 0
  bounds : 0 ≤ s ∧ s ≤ 1
  location : ∀ x, reflect reversed (p x-p i) =
    spin (run%4) (indexPoint (A (q*s/4)) (B (q*s/4)) (idx x).1 (idx x).2)
  step : ∀ x y, E x y → Hex ((idx y).1-(idx x).1) ((idx y).2-(idx x).2)

theorem Small.phase {t : ℝ} (ht : Small t) :
    ∃ s : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ q*s/4 = t := by
  have h : q*(4*t/q) = 4*t := mul_div_cancel₀ _ q_pos.ne'
  refine ⟨4*t/q,⟨div_nonneg (by linarith [ht.1]) q_nn,
    (div_le_iff₀ q_pos).mpr (by linarith [ht.2])⟩,?_⟩
  rw [h]
  ring

theorem N_reflect (e : Bool) (v : ℝ × ℝ) : N (reflect e v) = N v := by
  cases e <;> simp [reflect]

theorem Patch.seed (h : Patch E i j k) {p : ι → ℝ × ℝ}
    (unit : ∀ v w, E v w → N (p w-p v) = 1) :
    UnitTri (p j-p i) (p k-p i) := by
  refine ⟨unit _ _ h.first,unit _ _ h.second,?_⟩
  rw [sub_sub_sub_cancel_right,unit _ _ h.third]

theorem Patch.grid (h : Patch E i j k) {p : ι → ℝ × ℝ}
    (unit : ∀ v w, E v w → N (p w-p v) = 1) :
    ∃ (t : ℝ) (f : ℝ × ℝ → ℝ × ℝ), Small t ∧ Move f ∧
      ∀ x, OnGrid (A t) (B t) (f (p x-p i)) := by
  obtain ⟨t,f,ht,hc⟩ := (h.seed unit).normalize
  have hs := hc.step .first
  have hf := hc.move
  rw [hf.sub] at hs
  have hu : ∀ x y, E x y → N (f (p y) - f (p x)) = 1 :=
    fun x y he => by rw [← hf.sub, hf.norm,unit x y he]
  refine ⟨t,f,ht,hf,?_⟩
  intro v
  obtain ⟨w,he⟩ := h.covers v
  rw [hf.sub]
  exact ((h.connected v w he).grid (p:=fun x => f (p x)) hu
    (low_triangle ht.low) hs).1

/-- Every unit patch, including one with repeated developments, has a common
canonical lattice chart. In particular no preliminary lattice is assumed. -/
theorem Patch.chart (h : Patch E i j k) {p : ι → ℝ × ℝ}
    (unit : ∀ v w, E v w → N (p w-p v) = 1) : Nonempty (Chart E p i) := by
  classical
  obtain ⟨t,f,ht,hf,hg⟩ := h.grid unit
  obtain ⟨s,hs,hp⟩ := ht.phase
  obtain ⟨n,e,b,hn,he⟩ := hf.unspin
  have loc (v : ι) : ∃ z : ℤ × ℤ, reflect e (p v - p i) =
      spin n (indexPoint (A t) (B t) z.1 z.2) := by
    rw [he]
    have hm : OnGrid (A t) (B t) (if b then -f (p v-p i) else f (p v-p i)) := by
      cases b
      · exact hg v
      · exact (hg v).rev
    obtain ⟨z,hz⟩ := hm
    exact ⟨z,by rw [hz]⟩
  let I : ι → ℤ × ℤ := fun x => Classical.choose (loc x)
  have hi (x : ι) : reflect e (p x - p i) =
      spin n (indexPoint (A t) (B t) (I x).1 (I x).2) := Classical.choose_spec (loc x)
  let K := if s = 0 then n else n+4
  have hk : K < 8 ∧ (K < 4 ↔ s = 0) ∧ K%4 = n := by
    by_cases hx : s = 0 <;> simp [K,hx] <;> omega
  refine ⟨⟨K,s,e,I,hk.1,hk.2.1,hs,?_,?_⟩⟩
  · intro v
    rw [hk.2.2,hp]
    exact hi v
  · intro x y hv
    apply (low_triangle ht.low).unit_index.mp
    rw [index_sub, ← N_spin n, spin_sub, ← hi y, ← hi x, ← reflect_sub,
      sub_sub_sub_cancel_right,N_reflect,unit x y hv]

end
end Oct.Lattice
