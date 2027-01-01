import OctEventual
import OctPaint

/-! A fixed signed tree and the actual displacements of the limiting network.
No edge length is divided out after passage to the limit. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Arbor
open Oct.Marked Oct.Motion Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {A : Finset X} {K : List (X × X)}
  {M J : Type} {f : Option M → X}


open Oct.Select Oct.Lattice Oct.Pressure Filter Topology
namespace Skeleton
variable {t : Skeleton M J}

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_eq (b : Bool) (v : Vec) : sign b • v = signed b v := by
  cases b <;> simp [sign,signed]

def decorate {c : M ⊕ J → Fin 3} (hc : t.proper c) {σ : Fin 3 → Fin 3}
    (hs : Function.Injective σ) : Tree M J where
  outgoing := t.out
  depth := t.depth
  step := t.step
  sgn e := sign (t.inks e)
  unit e := by unfold sign; split <;> simp
  flip j b := by
    change sign (t.inks (t.child j b)) = _
    rw [next_ink]
    cases t.inks (.inr j) <;> simp [sign]
  colour := σ ∘ c
  before j b h := hc.1 j b (hs h)
  after j h := hc.2 j (hs h)

theorem signed_move {F : Vec → Vec} (h : Move F) (b : Bool) (x : Vec) :
    F (signed b x) = sign b • F x := by rw [←sign_eq,h.scalar]

theorem integrate {R : Tree M J} (ho : R.outgoing = t.out)
    {q : Tree.Node M J → Vec} (h0 : q none = 0)
    {s : ℝ} {l : M ⊕ J → ℝ}
    (hd : ∀ e, q (some e) - q (t.parent e) = R.diff s l e)
    (i : Tree.Node M J) : q i = R.nodePoint s l i := by
  have step (e : M ⊕ J) (ih : q (t.parent e) = R.nodePoint s l (t.parent e)) :
      q (some e) = R.nodePoint s l (some e) := by
    have a : R.parent e = t.parent e := by simp [Tree.parent,parent,ho]
    have b := R.difference s l e
    rw [a,← ih,← hd] at b
    exact sub_left_inj.mp b.symm
  rcases i with _ | i
  · exact h0
  induction i using t.node_induction with
  | base =>
    apply step
    rw [t.parent_first]
    exact h0
  | next j b ih =>
    apply step
    rwa [t.parent_child]

theorem limiting [Finite M] [Finite J] [Nonempty J] (t : Skeleton M J)
    {v : ℕ → M ⊕ J → Vec} {w : M ⊕ J → Vec}
    (hv : ∀ i, Tendsto (fun n => v n i) commonLimit (𝓝 (w i)))
    (hs : ∀ᶠ n in commonLimit, t.Stars n (normalize n ∘ v n)) :
    ∃ (R : Tree M J) (F : Vec → Vec) (s : ℝ), R.outgoing=t.out ∧ Move F ∧
      0 ≤ s ∧ s ≤ 1 ∧ ∀ e, F (w e) = R.diff s (N ∘ w) e := by
  let u := fun n => normalize n ∘ v n
  obtain ⟨j,hj⟩ := t.junction
  obtain ⟨c,hc⟩ := select_finite (hs.mono fun _ h => paint h hj)
  obtain ⟨k,hk⟩ := hc.exists
  let A := fun n => t.fan (u n) j
  obtain ⟨d,F,s,σ,hF,h0,h1,hσ,hd,hd'⟩ :=
    Regular.eventual (A:=A) (hs.mono fun _ h => h j)
  refine ⟨decorate hk.1 hσ,F,s,rfl,hF,h0,h1,?_⟩
  intro e
  have he : Tendsto (fun n => u n e) commonLimit (𝓝 (signed (t.inks e) (d (c e)))) := by
    have he' : Tendsto (fun n => signed (t.inks e) (A n (c e))) commonLimit
        (𝓝 (signed (t.inks e) (d (c e)))) := by
      cases t.inks e
      · exact (hd _).neg
      · exact hd _
    exact he'.congr' (hc.mono fun _ h => (h.2 e).symm)
  have heq : w e = N (w e) • signed (t.inks e) (d (c e)) := by
    refine tendsto_nhds_unique (hv e) (((smooth_limit along_id (hv e)).smul he).congr' ?_)
    refine Filter.Eventually.of_forall fun i => ?_
    change Smooth.G i (v i e) • normalize i (v i e) = _
    by_cases h : v i e = 0
    · simp [h,Select.normalize]
    exact smul_inv_smul₀ (Smooth.G_pos i h).ne' _
  have hm := congrArg F heq
  rw [hF.scalar,signed_move hF,hd',←mul_smul,mul_comm] at hm
  exact hm

end Skeleton
end Oct.Arbor
