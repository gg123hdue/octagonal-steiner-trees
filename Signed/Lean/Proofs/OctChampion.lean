import OctIndex
import OctTurn
import OctSplit

/-! Formal reduction of the marked octagonal problem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset
open scoped Classical

open Oct.Lattice
variable {V W : Type} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
  {D : Complex V} {s : Finset (Label D)} {o : Label D} {x : V → Vec}
  {m j k : ℕ} {R : ℝ}

structure Champion (m j k : ℕ) (R : ℝ) (D : Complex V) (s : Finset (Label D))
    (o : Label D) (x : V → Vec) : Prop where
  poly : Polygon D
  allV : vertices D=univ
  labels : Fintype.card V=k
  count : s.card=m
  root : o ∈ s
  pos : Positive D (dev x)
  origin : x o.val = 0
  slack : ∀ i, sqLen (x i)<4
  unit : cost D s x = 1
  strict : R < alpha * charge D s j x
  best : ∀ v ∈ scores (Fin k) m j, v.1 ≤ alpha * charge D s j x ∧
    (v.1 = alpha * charge D s j x → v.2 ≤ energy x)

theorem slack_sq (v : Vec) (b : ‖v‖ ≤ 1) : sqLen v < 4 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at b
  obtain ⟨a,c⟩ := max_le_iff.mp b
  have l := abs_le.mp a
  have t := abs_le.mp c
  unfold sqLen
  nlinarith [l.1,l.2,t.1,t.2]

theorem Peak.champion {B : Complex (Fin k)} {t : Finset (Label B)} {u : Label B}
    {y : Fin k → Vec} (w : Peak B t u m j R y) : Champion m j k R B t u y :=
  ⟨w.nice.1,w.nice.2.1,Fintype.card_fin k,w.nice.2.2.1,w.nice.2.2.2,w.positive,w.fit.2,
    fun i => slack_sq _ ((pi_norm_le_iff_of_nonneg zero_le_one).mp w.slack i),
    w.unit,w.strict,w.best⟩

theorem Champion.move (w : Champion m j k R D s o x) {f : Vec → Vec} (a : Move f) :
    Champion m j k R D s o (f ∘ x) := by
  refine ⟨w.poly,w.allV,w.labels,w.count,w.root,positive_move a w.poly w.pos,?_,?_,?_,?_,?_⟩
  · rw [Function.comp_apply,w.origin,a.zero_eq]
  · intro i
    rw [Function.comp_apply,a.euclidean]
    exact w.slack i
  · rw [cost_move a w.poly,w.unit]
  · rw [charge_move a w.poly]
    exact w.strict
  · rw [charge_move a w.poly,energy_move a]
    exact w.best

theorem Champion.change (w : Champion m j k R D s o x) {B : Complex W}
    {y : W → Vec} (a : V ≃ W) (g : IsoDisk D B (dev x) (dev y))
    (hg : ∀ i, g.toW i = a i) :
    Champion m j k R B (s.image g.label) (g.label o) y := by
  have p (i : V) : y (a i) = x i := by
    rw [← hg]
    exact congrArg Plane.pt (g.place i (by rw [w.allV]; simp))
  have hcharge : charge B (s.image g.label) j y=charge D s j x :=
    g.price_eq w.poly _ _
  refine ⟨g.polygon w.poly,?_,(Fintype.card_congr a).symm.trans w.labels,
    (card_image_of_injective _ g.lab_inj).trans w.count,mem_image_of_mem _ w.root,
    g.positive w.poly w.pos,?_,?_,(g.steiner_eq w.poly s).trans w.unit,?_,?_⟩
  · apply eq_univ_of_forall
    intro i
    obtain ⟨u,rfl⟩ := a.surjective i
    rw [← hg]
    exact g.inside _ (by rw [w.allV];simp)
  · change y (g.toW o.val)=0
    rw [hg,p,w.origin]
  · intro i
    obtain ⟨u,rfl⟩ := a.surjective i
    rw [p]
    exact w.slack _
  · rw [hcharge]
    exact w.strict
  · have he : energy y=energy x := by
      unfold energy
      rw [← a.sum_comp (fun i => (y i).1^2+(y i).2^2)]
      simp only [p]
    rw [hcharge,he]
    exact w.best

theorem Champion.reindex (w : Champion m j k R D s o x) (a : V ≃ W) :
    ∃ (B : Complex W) (g : IsoDisk D B (dev x) (dev (x ∘ a.symm))),
      (∀ i, g.toW i=a i) ∧
      Champion m j k R B (s.image g.label) (g.label o) (x ∘ a.symm) := by
  let g := IsoDisk.of_left (p:=dev x) (p':=dev (x ∘ a.symm)) (D:=D) a a.symm
    (fun i _ => a.symm_apply_apply i) (fun i _ => by simp [dev])
  exact ⟨_,g,fun _ => rfl,w.change a g (fun _ => rfl)⟩

theorem Champion.best_of (w : Champion m j k R D s o x)
    {y : V → Vec} (v : Valid D (dev y)) (h : y o.val=0)
    (small : ∀ i, sqLen (y i) ≤ 4) (b : cost D s y ≤ 1) :
    alpha * charge D s j y ≤ alpha * charge D s j x ∧
    (alpha * charge D s j y = alpha * charge D s j x → energy y ≤ energy x) :=
  w.best _ (reindex_score (Fintype.equivFinOfCardEq w.labels) w.allV w.poly v
    w.count w.root h small b j)

end Oct.Extremal
