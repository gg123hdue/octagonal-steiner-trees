import OctFillRecovery

/-! A budget exception has representatives in which the dual obstruction
is realized at a specified end rather than quantified over an empty set. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Fill
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.GridProof Oct.Proximity Oct.Model Oct.Switch

variable {F : V → V} {C U : Finset Grid} {i j : Grid}

namespace Motion

theorem witness_frame {m : ℕ} (p : Layout s A P) (slots : P.length≤m)
    (jam : ¬Approx s P m) :
    ∃ Q B a, Layout s B Q ∧ Q.length=P.length ∧ ink Q=ink P ∧ ¬Approx s Q m ∧
      a∈Q ∧ (∀ b∈Q, a.place p₅∈b.sites → b=a) := by
  obtain ⟨x,hx⟩ := card_pos.mp ((show 0<2 by decide).trans_le (Images.two p))
  rcases choose_leaf p.tree hx with ⟨b,e,f⟩|⟨l,a,z,R,d,tree,root,perm⟩
  · exact (jam (approx_of_fill (fillable p slots (.inl (f.symm ▸ block_outlet b))))).elim
  have paths := p.incidence.paths.exchange perm
  have single := Branches.one a
  obtain ⟨K,q⟩ := tree.accept (d.routes tree.cover single.cover paths)
  have base (u : Plane) (hu : u∈l) (w : Plane) (hw : w∈a.sites) :
      max (K u z) (a.threshold z w) ≤ dist u w := by
    rw [← q.tracks _ hu _ d.both.1,← a.level_eq _ d.both.2 _ hw]
    exact d.bridge tree.cover single.cover paths _ hu _ hw
  have drawing : ink P=ink (R++[a]) := by
    ext x;rw [NearBlocks.ink_cloud,NearBlocks.ink_cloud];simp only [NearBlocks.Cloud,perm.mem_iff]
  have combine (b : Block) (sites : b.sites=a.sites) (sz : b.scale=a.scale) (live : b.place p₅≠z) :
      ∃ Q B a, Layout s B Q ∧ Q.length=P.length ∧ ink Q=ink P ∧ ¬Approx s Q m ∧
        a∈Q ∧ (∀ b∈Q, a.place p₅∈b.sites → b=a) := by
    have new : Divide s l b.sites z := by rw [sites];exact d
    have pass (u : Plane) (hu : u∈l) (w : Plane) (hw : w∈b.sites) :
        max (K u z) (b.threshold z w) ≤ dist u w := by
      rw [sites] at hw
      simpa [Block.threshold,sz] using base u hu w hw
    have q' := Layout.join new q (.one b) pass
    have size : (R++[b]).length=P.length := (show (R++[b]).length=(R++[a]).length by simp).trans perm.length_eq.symm
    have art : ink (R++[b])=ink P := by
      rw [drawing,ink_append,ink_one,ink_append,ink_one,show part b=part a from Block.trace_eq_of_sites _ _ sites]
    refine ⟨_,_,b,q',size,art,?_,by simp,?_⟩
    · unfold Approx at jam ⊢
      rw [art];exact jam
    intro c mc here
    rcases List.mem_append.mp mc with old|atEnd
    · have solo : LeafMark s (R++[b]) b z := ⟨_,_,new,tree,.refl _⟩
      exact solo.terminal (site b (show p₅∈Model.six by simp [Model.six])) live (List.mem_append_left _ old) here
    exact List.mem_singleton.mp atEnd
  by_cases last : a.place p₅=z
  · apply combine a.opposite a.opposite_sites rfl
    rw [a.opposite_last,← last]
    intro same
    have e := Model.d05
    rw [a.inj same,dist_self] at e;linarith [u_pos]
  exact combine a rfl rfl last

theorem needed_rows {m : ℕ} (p : Layout s A P) (slots : P.length≤m) (jam : ¬Approx s P m) :
    ∃ Q B a, Layout s B Q ∧ Q.length=P.length ∧ ink Q=ink P ∧ Difficult s Q ∧ a∈Q ∧
      (∀ b∈Q, a.place p₅∈b.sites → b=a) ∧ Nonempty (Charges s Q) ∧
      ∀ c : Charges s Q, Pressure c ∧ ∃ i : ↥(tickets c),
        external a i.val.1.1 i.val.1.2 ∧ stuckAt c i := by
  obtain ⟨Q,B,a,j,size,art,bad,mark,alone⟩ := witness_frame p slots jam
  have frozen := structural j (size.trans_le slots) bad
  exact ⟨_,_,_,j,size,art,frozen,mark,alone,charges_exist j,fun c => frozen.2.2.2.2.2 c a mark alone⟩

end Motion
end Oct.Fill
#print axioms Oct.Fill.Motion.needed_rows
