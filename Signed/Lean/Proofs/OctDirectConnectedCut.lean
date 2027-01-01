import OctDirectConnectedCapture

/-! Closed separation at the head of an indispensable edge. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace Oct.Direct.CutImage
open Oct.Lattice Oct.Marked Motion.PlaneLift Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K : Net} {C : Set Plane} {x y z : Plane}

private def side (K : Net) (P : Plane → Prop) : Net := K.filter (fun e => decide (P e.1))

private theorem on_side (P : Plane → Prop) (z : Plane) :
    z ∈ Plane.chords.trace (side K P) ↔ ∃ e ∈ K, P e.1 ∧ z ∈ Plane.chords.join e.1 e.2 := by
  change (∃ e ∈ side K P, z ∈ Plane.chords.join e.1 e.2) ↔ _
  simp [side,and_assoc]

private theorem hit {P : Plane → Prop} (stable : ∀ e ∈ K, P e.1 ↔ P e.2)
    (k : Linked K y z) (distinct : z ≠ y) (p : P z) : z ∈ Plane.chords.trace (side K P) := by
  rw [on_side]
  by_contra! no
  apply distinct
  apply (k (fun t => z = t) ?_).mpr rfl
  intro e he
  constructor
  · intro a
    have u := no _ he (a ▸ p)
    exact (u (a.symm ▸ Plane.chords.left _ _)).elim
  intro b
  have u := no _ he ((stable _ he).mpr (b ▸ p))
  exact (u (b.symm ▸ Plane.chords.right _ _)).elim

theorem head_required (h : Bridge.Rooted.Least dist s ((x,y)::K))
    (positive : ∀ ⦃e⦄, e ∈ (x,y)::K → 0 < dist e.1 e.2)
    (conn : IsPreconnected C) (inc : ↑s ⊆ C) (cover : C ⊆ Plane.chords.trace ((x,y)::K)) :
    x ∈ C := by
  have pos : 0 < dist x y := positive (e:=(x,y)) List.mem_cons_self
  let P := Linked K x
  have px : P x := Linked.self _ _
  have ny : ¬ P y := h.indispensable pos
  have stable (e) (he : e ∈ K) : P e.1 ↔ P e.2 := by
    have l := linked_edge (x:=e.1) (y:=e.2) he
    exact ⟨fun p => p.trans l,fun q => q.trans l.symm⟩
  let U := Plane.chords.trace (side K P)
  let W := Plane.chords.trace (side K (fun z => ¬P z))
  let D := Plane.chords.join x y
  have cu : IsClosed U := (Plane.chords.trace_compact _).isClosed
  have cw : IsClosed (D ∪ W) := (Plane.chords.compact x y).isClosed.union
    (Plane.chords.trace_compact _).isClosed
  have incl : C ⊆ U ∪ (D ∪ W) := by
    intro v hv
    obtain ⟨e,m,l⟩ := cover hv
    rcases List.mem_cons.mp m with rfl|em
    · exact .inr (.inl l)
    by_cases ok : P e.1
    · exact .inl ((on_side _ _).mpr ⟨_,em,ok,l⟩)
    exact .inr (.inr ((on_side _ _).mpr ⟨_,em,ok,l⟩))
  by_contra missed
  obtain ⟨a,ma,b,mb,ax,by'⟩ := h.cut pos
  have ua : a ∈ U := hit stable ax (fun e => missed ((show a = x from e) ▸ inc ma)) ((ax P stable).mp px)
  have wb : b ∈ D ∪ W := by
    by_cases eq : b = y
    · rw [eq];exact .inl (Plane.chords.right _ _)
    exact .inr (hit (P:=fun v => ¬P v) (fun e he => not_congr (stable e he)) by' eq
      (fun p => ny ((by' P stable).mpr p)))
  obtain ⟨v,vc,vu,vw⟩ := isPreconnected_closed_iff.mp conn U (D ∪ W) cu cw incl
    ⟨a,inc ma,ua⟩ ⟨b,inc mb,wb⟩
  obtain ⟨e,me,pe,ve⟩ := (on_side P v).mp vu
  have whole {e : Plane × Plane} (me : e ∈ K) : e ∈ (x,y)::K := List.mem_cons_of_mem _ me
  have mark (ve' : v = e.1 ∨ v = e.2) : P v := by
    rcases ve' with rfl|rfl
    · exact pe
    exact (stable _ me).mp pe
  rcases vw with arm|other
  · have neq : e ≠ (x,y) := by
      intro eq
      subst e
      exact ny ((stable _ me).mp pe)
    obtain ⟨ends,k⟩ := contact (f:=(x,y)) h (whole me) List.mem_cons_self neq
      (positive (whole me)) pos ve arm
    exact (show v ≠ x from fun e => missed (e ▸ vc))
      (k.resolve_right (fun eq => ny ((show v = y from eq) ▸ mark ends)))
  obtain ⟨f,mf,pf,vf⟩ := (on_side (fun z => ¬P z) v).mp other
  have ne : e ≠ f := by rintro rfl;exact pf pe
  obtain ⟨ends,k⟩ := contact h (whole me) (whole mf) ne
    (positive (whole me)) (positive (whole mf)) ve vf
  have ok := mark ends
  rcases k with rfl|rfl
  · exact pf ok
  exact pf ((stable _ mf).mpr ok)

end Oct.Direct.CutImage

#print axioms Oct.Direct.CutImage.head_required
