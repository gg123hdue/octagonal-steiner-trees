import BridgeFixedLive
/-! No global injectivity or optimality of perturbations is assumed in the passage from the closed domain to regular motions. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice Oct.Marked Oct.Smooth
open Oct.Motion (XY)
open Oct.Extremal (dev cost)
open scoped Classical
open Filter _root_.Topology

variable {M J V : Type} [DecidableEq V]
variable {A : Motion.Tree M J} {T : Motion.Mesh V} {a : Option M ↪ V}
variable {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {lift : Node M J → T.Pt}

open Oct.Extremal (plain Clear)
open Oct.Arbor (anchors markedHome chosen home_eq)

variable [Fintype M] [Fintype J] [Fintype V]

/-- A strict open margin against passing through any label that is not
the endpoint of the corresponding edge. -/
def CleanRods (A : Motion.Tree M J) (T : Motion.Mesh V)
    (p : V → XY) (lift : Node M J → T.Pt) : Prop :=
  ∀ e i, T.atLabel i = lift (A.parent e) ∨ T.atLabel i = lift (some e) ∨
    T.oct p (lift (A.parent e)) (lift (some e)) <
      T.oct p (lift (A.parent e)) (T.atLabel i) + T.oct p (T.atLabel i) (lift (some e))

theorem Limit.clean_rods (h : Limit A T p (markedHome T a) lift 0 s l)
    (full : ∀ e, 0 < l e) : CleanRods A T p lift := by
  intro e i
  have tie := T.oct_triangle p (lift (A.parent e)) (T.atLabel i) (lift (some e))
  rcases tie.eq_or_lt with eq | more
  · have mark := h.no_other (e:=e) (.inl (by rw [Limit.bonds,h.src,h.dst]))
      (by rw [h.distance];exact full e) i eq.symm
    rcases mark with first|last
    · exact .inl first.1
    · exact .inr (.inl last.1)
  exact .inr (.inr more)

omit [Fintype M] [Fintype J] [Fintype V] in
theorem Fixed.persist (h : Fixed A T a p s l lift)
    (inner : ∀ j, T.Interior (lift (joint j)))
    {v : Node M J} {i : V} (eq : T.atLabel i = lift v)
    {q : V → XY} {s' : ℝ} {l' : M ⊕ J → ℝ} {y : Node M J → T.Pt}
    (other : Fixed A T a q s' l' y) : T.atLabel i = y v := by
  rcases v with _|m|j
  · rw [other.root,←h.root];exact eq
  · rw [other.mark,←h.mark];exact eq
  exact ((inner j).1 i eq.symm).elim

omit [Fintype V] in
theorem Frozen.recover (h : Frozen A T a p s l lift)
    [Finite V] (pos : Positive T.faces (dev p))
    (many : 2 ≤ Fintype.card M) (full : ∀ e, 0 < l e)
    (inner : ∀ j, T.Interior (lift (joint j)))
    (clean : CleanRods A T p lift) : Live A T p l lift := by
  refine ⟨pos,full,inner,?_⟩
  intro e
  obtain ⟨u,k⟩ := h.toFixed.visible pos e
  refine ⟨u,limit_clear k ?_ ?_ pos⟩
  · intro t ht i eq
    have good : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
    have left := k.left good
    have right := k.right good
    rw [eq,h.distance] at left right
    rcases clean e i with first|last|strict
    · rw [first,show T.oct p _ _=0 from (T.polygon.travel _).refl _] at left
      exact (mul_pos ht.1 (full e)).ne left
    · rw [last,show T.oct p _ _=0 from (T.polygon.travel _).refl _] at right
      exact (mul_pos (sub_pos.mpr ht.2) (full e)).ne right
    rw [left,right,h.distance] at strict
    linarith only [strict]
  · obtain ⟨j,root⟩ := station_exists A many
    obtain ⟨b,rfl⟩ := A.outgoing.surjective e
    rcases b with _|⟨i,b⟩
    · right
      rw [show A.outgoing none = .inr j from root]
      exact inner j
    · left
      change T.Interior (lift (A.parent (A.child i b)))
      rw [parent_child]
      exact inner i

variable {ι : Type*} {F : Filter ι} {w : FixedState M J T} {z : ι → FixedState M J T}

omit [Fintype M] [Fintype J] [Fintype V] in
theorem fixed_oct_sites (hz : Tendsto z F (𝓝 w)) (v : Node M J) :
    Tendsto (fun i => (z i).2.2 v) F (𝓝 (w.2.2 v)) :=
  tendsto_pi_nhds.mp hz.snd_nhds.snd_nhds v

theorem fixed_clean_near (h : w ∈ states A T a)
    (inner : ∀ j, T.Interior (w.2.2 (joint j)))
    (clean : CleanRods A T w.1 w.2.2) (hz : Tendsto z F (𝓝 w))
    (ok : ∀ᶠ i in F, z i ∈ states A T a) :
    ∀ᶠ i in F, CleanRods A T (z i).1 (z i).2.2 := by
  refine eventually_all.mpr fun e => eventually_all.mpr fun j => ?_
  rcases clean e j with first|last|strict
  · exact ok.mono fun _ k => .inl (h.toFixed.persist inner first k.toFixed)
  · exact ok.mono fun _ k => .inr (.inl (h.toFixed.persist inner last k.toFixed))
  have x := fixed_oct_sites hz (A.parent e)
  have y := fixed_oct_sites hz (some e)
  have constant : Tendsto (fun _ : ι => T.atLabel j) F (𝓝 (T.atLabel j)) := tendsto_const_nhds
  have near := (T.oct_limit hz.fst_nhds x y).eventually_lt
    ((T.oct_limit hz.fst_nhds x constant).add (T.oct_limit hz.fst_nhds constant y)) strict
  exact near.mono fun _ k => .inr (.inr k)

theorem fixed_live_near (h : w ∈ states A T a)
    (many : 2 ≤ Fintype.card M) (pos : Positive T.faces (dev w.1))
    (full : ∀ e, 0 < w.2.1.1 e) (inner : ∀ j, T.Interior (w.2.2 (joint j)))
    (clean : CleanRods A T w.1 w.2.2) (hz : Tendsto z F (𝓝 w))
    (ok : ∀ᶠ i in F, z i ∈ states A T a) :
    ∀ᶠ i in F, Live A T (z i).1 (z i).2.1.1 (z i).2.2 := by
  have centres : ∀ᶠ i in F, ∀ j, T.Interior ((z i).2.2 (joint j)) :=
    eventually_all.mpr fun j =>
      fixed_oct_sites hz (joint j) ((open_interior T).mem_nhds (inner j))
  have arms : ∀ᶠ i in F, ∀ e, 0 < (z i).2.1.1 e := eventually_all.mpr fun e =>
    (tendsto_pi_nhds.mp hz.snd_nhds.fst_nhds.fst_nhds e).eventually
      (lt_mem_nhds (full e))
  filter_upwards [ok,hz.fst_nhds.eventually (T.positive_near w.1 pos),arms,centres,
    fixed_clean_near h inner clean hz ok] with i a b c d e
  exact a.recover b many c d e

theorem fixed_recovery (h : w ∈ states A T a)
    (many : 2 ≤ Fintype.card M) (pos : Positive T.faces (dev w.1))
    (minimum : 1 ≤ cost T.faces (anchors T a) w.1)
    (clear : Clear T.faces (anchors T a) w.1)
    (level : 1 ≤ alpha * plain T.faces (anchors T a) w.1)
    (hz : Tendsto z F (𝓝 w)) (ok : ∀ᶠ i in F, z i ∈ states A T a) :
    ∀ᶠ i in F, Live A T (z i).1 (z i).2.1.1 (z i).2.2 := by
  have full := h.live many pos minimum clear level
  have clean := (h.limit pos minimum clear).clean_rods full.full
  exact fixed_live_near h many pos full.full full.inner clean hz ok

omit [Fintype M] [Fintype J] in
theorem fixed_slack (slack : ∀ i, sqLen (w.1 i) < 4) (hz : Tendsto z F (𝓝 w)) :
    ∀ᶠ i in F, ∀ v, sqLen ((z i).1 v) < 4 := by
  have c : Continuous sqLen := by unfold sqLen;fun_prop
  exact eventually_all.mpr fun v =>
    ((c.tendsto _).comp (tendsto_pi_nhds.mp hz.fst_nhds v)).eventually (gt_mem_nhds (slack v))

variable {K : Type} [DecidableEq M] [DecidableEq K] [Fintype K]
  {U : Motion.Mesh (Motion.Labels M K)}
  {q : FixedState M J U} {r : ι → FixedState M J U}

theorem fixed_layout_near (h : q ∈ states A U (chosen M K))
    (many : 2 ≤ Fintype.card M) (pos : Positive U.faces (dev q.1))
    (minimum : 1 ≤ cost U.faces (anchors U (chosen M K)) q.1)
    (clear : Clear U.faces (anchors U (chosen M K)) q.1)
    (level : 1 ≤ alpha * plain U.faces (anchors U (chosen M K)) q.1)
    (slack : ∀ i, sqLen (q.1 i) < 4)
    (hz : Tendsto r F (𝓝 q)) (ok : ∀ᶠ i in F, r i ∈ states A U (chosen M K)) :
    ∀ᶠ i in F, ∃ x : Motion.Layout M J K, x.T=A ∧ x.p=(r i).1 ∧
      x.l=(r i).2.1.1 ∧ x.s=(r i).2.1.2 ∧ (∑ e, x.l e) = 1 ∧
      Positive U.faces (dev x.p) ∧ (∀ v, sqLen (x.p v) < 4) ∧ Nonempty (x.Regular U) := by
  filter_upwards [ok,fixed_recovery h many pos minimum clear level hz ok,
    fixed_slack slack hz] with i entry live cap
  obtain ⟨x,xA,px,lx,sx,reg⟩ := entry.layout live
  refine ⟨x,xA,px,lx,sx,?_,?_,?_,reg⟩
  · rw [lx];exact entry.one
  · rw [px];exact live.pos
  · rw [px];exact cap

end Oct.Bridge.Rooted
