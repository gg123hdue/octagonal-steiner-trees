import OctThree
import BridgeOutcome
/-! Passing from the scaled outer drawing to the hypothesis of
the combinatorial and topological unit theorem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.Motion Oct.Lattice Numbering Finset Filter
open scoped Topology Classical

variable {m j : ℕ} {R L : ℝ}

open Oct.Bridge.Rooted (Source Limit Verdict)

namespace Apex
variable {U : DiskAt m} {p : CoordAt m} {A : Flow m} {s : ℝ} {d : Lengths m}
    {home : Option (Fin (m-1)) ≃ Label U.faces} (h : Apex U p A s d home)
include h

theorem uncut : Clear U.faces univ p := by
  intro i l u k
  exact h.first.uncut U.polygon (h.pos.valid U.polygon)
    (label_total U (by have := h.four;omega)) h.bad (mem_univ i) k

theorem lower : ¬Violation U.faces (dev p) id alpha (Fintype.card (Fin (m-1))) := by
  rintro ⟨B,b,k⟩
  rw [Fintype.card_fin] at b
  exact not_lt.mpr (h.first.smaller U.polygon (h.pos.valid U.polygon)
    (show B.card < m by have := h.four;omega)) k

theorem source (survive : Arbor.Survive) :
    ∃ lift, Source A U p home lift 0 s d := by
  obtain ⟨D⟩ := h.drawing
  have full : univ.image home.toEmbedding = univ :=
    image_univ_of_surjective home.surjective
  have many : 3 ≤ Fintype.card (Fin (m-1)) := by
    rw [Fintype.card_fin];have := h.four;omega
  have bound : 0 ≤ s ∧ s ≤ 1 := by rcases h.pure with e|e <;> simp [e]
  have weak := Limit.of_drawing D h.pos bound.1 bound.2 h.nonneg
    (by rw [full,h.exact_cost]) (by rw [full];exact h.uncut)
  obtain ⟨pos,inside,st⟩ := survive weak ((by decide : 2 ≤ 3).trans many)
    (by rw [full,←h.exact_cost];exact h.bad.le)
  exact ⟨D.lift,h.pure,many,pos,⟨h.pos,weak.labels,inside,weak.placed,st⟩,
    h.unit,h.exact_cost.ge,h.lower,h.optimal⟩

theorem excludes (v : Verdict A U p 0 s d) : False := by
  rcases v with a|⟨a,_⟩
  · exact lt_asymm h.bad a
  · exact h.bad.ne a

end Apex
theorem obstruction (survive : Arbor.Survive) (h : Least m) :
    ∃ (U : DiskAt m) (p : CoordAt m) (A : Flow m) (s : ℝ) (d : Lengths m)
      (home : Option (Fin (m-1)) ≃ Label U.faces)
      (lift : Tree.Node (Fin (m-1)) (Fin (m-2)) → U.Pt),
      Apex U p A s d home ∧ Source A U p home lift 0 s d ∧ ¬ Verdict A U p 0 s d := by
  obtain ⟨_,_,_,_,_,seq⟩ := Sequence.extract h survive
  obtain ⟨p,A,s,d,home,w⟩ := seq.apex
  obtain ⟨lift,r⟩ := w.source survive
  exact ⟨_,p,A,s,d,home,lift,w,r,w.excludes⟩

end Oct.Extremal
