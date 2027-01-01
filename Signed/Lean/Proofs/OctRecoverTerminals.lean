import OctRecoverAlign

/-! Qualitative recovery from the unmarked network image. The two
layouts may start with independent sets of terminals. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

open Oct.Direct

theorem terminal_subset (p : Layout s A P) (q : Layout t B Q) (same : ink P = ink Q) :
    s ⊆ t := by
  intro z hz
  obtain ⟨a,ma,za⟩ := (p.tree.cover z).mp hz
  obtain ⟨x,edge⟩ := short_set za
  have h := ((edges_at (.inl edge : Link a z x)).resolve_left (fun j => j.free za)).2.2
  obtain ⟨d,f,g,k,j⟩ := h.frame
  obtain ⟨b,mb,w,scale⟩ := match_frame p q same ma j
  rcases j.cover z (.inr edge) with e|e|e
  · rw [e] at za ⊢
    rcases w.kind with ⟨_,mark⟩|⟨_,joint⟩
    · rw [scale];exact q.tree.cover.member mb mark
    have hit := p.tree.cover.member ma za
    rw [scale] at hit
    exact (((show Hub Q _ from ⟨_,mb,joint⟩).transfer p same.symm.subset).not_site p hit).elim
  · rw [e] at hz
    exact ((j.rail_hub ma).not_site p hz).elim
  rw [e];exact q.tree.cover.member mb w.tip.mark

theorem terminals_eq (p : Layout s A P) (q : Layout t B Q) (same : ink P = ink Q) : s=t :=
  Subset.antisymm (terminal_subset p q same) (terminal_subset q p same.symm)

theorem family_eq (p : Layout s A P) (q : Layout t B Q) (same : ink P = ink Q) :
    siteFamily P = siteFamily Q := by
  obtain rfl := terminals_eq p q same
  exact Images.same_sites p q same

theorem unmarked_iff (p : Layout s A P) (q : Layout t B Q) :
    ink P = ink Q ↔ s=t ∧ siteFamily P = siteFamily Q :=
  ⟨fun h => ⟨terminals_eq p q h,family_eq p q h⟩,fun h => trace_same_sites h.2⟩

theorem exact_terminals {C : Set Plane} (two : 2 ≤ s.card) (many : 2 ≤ t.card)
    (xs : Exact s) (xt : Exact t) (cs : ConnectedOpt s C) (ct : ConnectedOpt t C) : s=t := by
  obtain ⟨_,_,p,e⟩ := (every_connected two xs).mp cs
  obtain ⟨_,_,q,h⟩ := (every_connected many xt).mp ct
  exact terminals_eq p q (e.symm.trans h)

end Oct.Recover
#print axioms Oct.Recover.terminals_eq
#print axioms Oct.Recover.family_eq
#print axioms Oct.Recover.unmarked_iff
#print axioms Oct.Recover.exact_terminals
