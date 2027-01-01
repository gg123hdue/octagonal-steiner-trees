import MarkedGrid

/-! A lifted homothetic triangle, including the whole radial and
transverse families and the obstruction on the final open base. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Oct.Lattice Filter
open scoped Topology

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {z x y : T.Pt} {a b : ℝ → T.Pt} {t r s : ℝ} {F : ℝ → ℝ → T.Pt}

theorem RadialData.homothety (h : RadialData T p z x y a b) :
    ∃ r F, TriLift T p z a b r F ∧
    ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) Square ∧
    (∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ s ∈ Set.Ioo (0:ℝ) 1, T.Interior (F t s)) ∧
    (r = 1 ∨ ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ i, F 1 s = T.atLabel i) := by
  obtain ⟨r,hr,prior,stop⟩ := h.range
  obtain ⟨f,w⟩ := h.rows hr prior
  obtain ⟨F,g⟩ := w.finish
  refine ⟨r,F,g,g.cont h.hp,?_,hr.2.eq_or_lt.imp_right (fun l => stop l _ g.top)⟩
  intro t ht
  have lo := mul_pos hr.1 ht.1
  have hi := mul_lt_of_lt_one_right hr.1 ht.2
  have mid : r*t ∈ Set.Ioo (0:ℝ) 1 := ⟨lo,hi.trans_le hr.2⟩
  have row := g.base t ⟨ht.1.le,ht.2.le⟩
  have free := (prior (r*t) ⟨lo,hi⟩).2.free row
  exact (base_interior h.hp h.u h.v h.area mid (h.left _ mid) (h.right _ mid)
    row (fun u hu => free u ⟨hu.1.le,hu.2.le⟩)).clear

end Oct.Marked
