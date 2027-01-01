import OctLatticeGrow
import OctLatticeRecord

/-!
The incidence tree determines every merge threshold and every MST edge multiset.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

variable {s : Finset Plane} {P : List Block} {A : Matrix}
    {x y : Plane} {b : Block} {a : ℝ}

theorem Layout.local_level (h : Layout s A P) (m : b ∈ P)
    (hx : x ∈ b.sites) (hy : y ∈ b.sites) (ne : x ≠ y) : level s x y = b.scale := by
  induction h with
  | one c =>
    obtain rfl := List.mem_singleton.mp m
    rw [b.level_eq _ hx _ hy,Block.threshold,ite_eq_right ne]
  | join d l r test i j =>
    have h := d.valid l.tracks r.tracks test
    rcases List.mem_append.mp m with u|u
    · rw [d.project h _ (l.tree.cover.member u hx) _ (l.tree.cover.member u hy)]
      exact i u
    rw [d.flip.project h.flip _ (r.tree.cover.member u hx) _ (r.tree.cover.member u hy)]
    exact j u

theorem Layout.few (h : Layout s A P) :
    P.Pairwise (fun a b => (a.sites ∩ b.sites).card ≤ 1) := by
  induction h with
  | one b => simp
  | join d l r _ i j =>
    refine List.pairwise_append.mpr ⟨i,j,?_⟩
    intro a ha b hb
    have sub := inter_subset_inter (l.tree.cover.member ha) (r.tree.cover.member hb)
    exact (card_le_card sub).trans (by rw [d.joint,card_singleton])

theorem Layout.nodup (h : Layout s A P) : P.Nodup :=
  h.few.imp (by
    intro a b q e
    subst b
    rw [inter_self,a.card] at q
    omega)

namespace Incidence

theorem decompose (h : Incidence s P) : ∃ R A, P.Perm R ∧ Layout s A R := by
  obtain ⟨_,hb⟩ := List.exists_mem_of_ne_nil P h.nonempty
  obtain ⟨_,p,_,_,ready⟩ := h.begin_with hb
  exact ⟨_,_,p,ready⟩

theorem local_level (h : Incidence s P) (m : b ∈ P)
    (hx : x ∈ b.sites) (hy : y ∈ b.sites) (ne : x ≠ y) : level s x y = b.scale := by
  obtain ⟨_,_,p,g⟩ := h.decompose
  exact g.local_level (p.mem_iff.mp m) hx hy ne

theorem threshold (h : Incidence s P) (hx : x ∈ s) (hy : y ∈ s) (pos : 0 ≤ a) :
    Route P a x y ↔ level s x y ≤ a := by
  obtain ⟨_,_,p,g⟩ := h.decompose
  exact ⟨fun u => u.lower h.cover pos,fun k =>
    (g.route x hx y hy).mono (fun _ hb => p.mem_iff.mpr hb) k⟩

theorem nodup (h : Incidence s P) : P.Nodup := by
  obtain ⟨_,_,p,g⟩ := h.decompose
  exact p.symm.nodup g.nodup

theorem mst (h : Incidence s P) {E : List (Plane × Plane)} (tree : Record s E)
    (opt : weight dist E = terminalPrice s) :
    edgeLengths E = (5 : ℕ) • (↑(P.map Block.scale) : Multiset ℝ) := by
  obtain ⟨_,_,p,g⟩ := h.decompose
  rw [g.mst tree opt,Multiset.coe_eq_coe.mpr (p.map Block.scale)]

end Incidence

end Assembly

end
end Oct.Lattice
