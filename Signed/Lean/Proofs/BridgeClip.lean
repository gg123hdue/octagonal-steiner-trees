import BridgeCutPart
/-! Pruning at the first marked site on every outward path, with zero edges permitted inside the retained piece. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray XY)
open Oct.Marked Oct.Smooth
open Oct.Extremal (dev cost plain plain_ultra)
open Oct.Arbor (anchors)
open scoped Classical


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m n : Option M}
  {u v w : Limb M J}

variable {V : Type} [DecidableEq V] {A : Motion.Mesh V} {a : Option M ↪ V}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}

open Finset
variable [Fintype M] [Fintype J]

theorem Frozen.clip_tip (h : Frozen T A a p t l g) (b : Track T τ x u)
    (mark : m ∈ u.owners) (seen : touches A p g m u.root) :
    ∃ P, Front T A a p t l g x u P := by
  let P := Part.single A (leaving T x u.key) (T.colour u.key)
    (leaving_unit T x u.key) (l u.key) (g x) (g u.root) m
  have names : P.names = {m} := by
    change univ.image (fun _ : Unit => m) = _
    simp
  have cost : P.weight = l u.key := by
    change (∑ _ : Unit ⊕ Empty, l u.key) = _
    simp
  refine ⟨P,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · rintro (i|j)
    · cases i;exact ⟨h.nonneg u.key,h.toFixed.directed b.link.rev⟩
    · nomatch j
  · rw [names]
    exact singleton_subset_iff.mpr mark
  · intro i k _
    exact Subsingleton.elim (α:=Unit) i k
  · intro i;exact seen
  · intro j;nomatch j
  · intro S sub
    have hm : m ∈ S := sub (names.symm ▸ mem_singleton_self m)
    have upper := cutPrice_subadd (A:=A) (p:=p) (a:=a) hm (mem_insert_self m u.owners)
    rw [union_insert,insert_eq_of_mem (mem_union_left _ hm)] at upper
    have cut := h.outward b m
    unfold touches at seen
    rw [seen,zero_add] at cut
    rw [cost,Limb.toll]
    linarith only [upper,cut]

variable {P Q : Part A M}

omit [Fintype M] [Fintype J] in
theorem Front.ready (link : Across T e (joint j) x) (cyclic : Cyclic T τ e u.key v.key)
    (lft : Track T τ (joint j) u) (rgt : Track T τ (joint j) v)
    (f : Front T A a p t l g (joint j) u P) (r : Front T A a p t l g (joint j) v Q) :
    Join.Ready P.tree Q.tree (leaving T x e) (T.colour e) := by
  have colors := cyclic.distincts
  have rev : leaving T x e = T.sgn (.inr j) := by rw [link.rev.neg,link.exit,neg_neg]
  refine ⟨leaving_unit _ _ _,?_,?_,?_,?_,?_⟩
  · change P.tree.sgn P.start = _
    rw [f.sign,lft.link.rev.exit,rev]
  · change Q.tree.sgn Q.start = _
    rw [r.sign,rgt.link.rev.exit,rev]
  · change _ ≠ P.tree.colour P.start
    rw [f.colour];exact colors.1
  · change _ ≠ Q.tree.colour Q.start
    rw [r.colour];exact colors.2.1
  · change P.tree.colour P.start ≠ Q.tree.colour Q.start
    rw [f.colour,r.colour];exact colors.2.2

theorem Frozen.clip_fork (h : Frozen T A a p t l g) (b : Glued T τ (.fork e j u v) w)
    (free : ∀ i, ¬ touches A p g i (joint j))
    (f : Front T A a p t l g (joint j) u P) (r : Front T A a p t l g (joint j) v Q) :
    ∃ B, Front T A a p t l g w.root (.fork e j u v) B := by
  cases b.left with
  | fork z cycle left right =>
    have ready := f.ready z cycle left right r
    let B := P.splice Q (l e) ready (g w.root) (g (joint j))
    have dis (i : P.I) (k : Q.I) : P.name i ≠ Q.name k := by
      intro same
      have pin := f.belongs (P.has i)
      have red := Limb.in_owners.mp (r.belongs (Q.has k))
      rw [same] at pin
      exact b.shift_left.exclusive (List.mem_append_left _ red) (Limb.in_owners.mp pin)
    have tags : B.names = P.names ∪ Q.names := Part.splice_names _ _ _ _ _ _
    have price : B.weight = l e + P.weight + Q.weight := Part.splice_weight _ _ _ _ _ _
    refine ⟨B,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
    · exact Join.beams ready ⟨h.nonneg e,h.toFixed.directed z.rev⟩ f.arms r.arms f.origin r.origin
    · rw [tags,Limb.fork_owners]
      exact union_subset_union f.belongs r.belongs
    · rintro (i|i) (k|k) eq
      · exact congrArg Sum.inl (f.distinct eq)
      · exact (dis i k eq).elim
      · exact (dis k i eq.symm).elim
      · exact congrArg Sum.inr (r.distinct eq)
    · rintro (i|i)
      · exact f.ends i
      · exact r.ends i
    · rintro (_|i|k) m
      · exact ((A.polygon.travel _).nn (g (joint j)) (g (leaf m))).lt_of_ne
          (fun eq => free m eq.symm)
      · exact f.free i m
      · exact r.free k m
    · intro S sub
      rw [tags] at sub
      have lsub : P.names ⊆ S := (union_subset_iff.mp sub).1
      have rsub : Q.names ⊆ S := (union_subset_iff.mp sub).2
      have lo := f.residue S lsub
      have hi := r.residue (S ∪ u.owners) (rsub.trans subset_union_left)
      rw [Limb.fork_owners,←union_assoc,Limb.toll,Limb.fork_inside,Limb.key,price]
      linarith only [lo,hi]

theorem Frozen.clip (h : Frozen T A a p t l g)
    (level : 1 ≤ alpha * plain A.faces (anchors A a) p) (b : Glued T τ u w)
    (step : ∀ i, touches A p g i u.root → ¬ touches A p g i w.root) :
    ∃ P, Front T A a p t l g w.root u P := by
  induction u generalizing w with
  | tip e i =>
    exact h.clip_tip b.left (m:=i) (by simp [Limb.marks]) ((A.polygon.travel _).refl _)
  | fork e j l r il ir =>
    by_cases seen : ∃ i, touches A p g i (joint j)
    · obtain ⟨i,s⟩ := seen
      exact h.clip_tip b.left (h.cut_owner level b s (step i s)) s
    have free := not_exists.mp seen
    obtain ⟨P,f⟩ := il b.shift_left (fun i _ => free i)
    obtain ⟨Q,k⟩ := ir b.shift_right (fun i _ => free i)
    exact h.clip_fork b free f k

end Oct.Bridge.Rooted
