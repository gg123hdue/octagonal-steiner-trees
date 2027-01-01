import OctLatticeRetraction
import OctLatticeCriterion

/-!
Connected rank equality yields the recursive decomposition, with the same block occurrences.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

variable {s l r : Finset Plane} {P Q : List Block} {b : Block}

theorem Covers.exchange (h : Covers s P) (perm : P.Perm Q) : Covers s Q := by
  intro x
  rw [h]
  simp only [perm.mem_iff]

theorem Covers.mono (h : Covers s (P++Q)) (k : Covers l P) : l ⊆ s := by
  intro x hx
  obtain ⟨b,hb,w⟩ := (k x).mp hx
  exact h.member (List.mem_append_left _ hb) w

theorem Covers.snoc (k : Covers l P) (b : Block) : Covers (l ∪ b.sites) (P++[b]) := by
  intro x
  rw [mem_union,k]
  simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left]

theorem Covers.equal (h : Covers s P) (k : Covers l P) : s = l := by
  ext x
  rw [h,k]

theorem touching (g : Covers s (P++Q)) (k : Covers l P) (h : Routes s (P++Q))
    (ne : l.Nonempty) (more : Q ≠ []) : ∃ b ∈ Q, (l ∩ b.sites).Nonempty := by
  obtain ⟨y,hy⟩ := ne
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil Q more
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < b.sites.card by rw [b.card];decide)
  have path := h _ (g.mono k hy) _ (g.member (List.mem_append_right _ hb) hx)
  by_contra no
  have bad (t : Block) (ht : t ∈ Q) (w : (l ∩ t.sites).Nonempty) : False :=
    no ⟨_,ht,w⟩
  have endpt := path.inside hy (by
    intro t ht z hz i
    rcases List.mem_append.mp ht with a|a
    · exact k.member a
    have n : (l ∩ t.sites).Nonempty := ⟨z,mem_inter.mpr ⟨i,hz⟩⟩
    exact (bad t a n).elim)
  exact bad b hb ⟨x,mem_inter.mpr ⟨endpt,hx⟩⟩

/-- The vertex bound and its equality case are proved simultaneously.
A connected prefix can always be extended, and equality prevents a second
terminal of intersection in every such extension. -/
theorem expand {s l : Finset Plane} {P Q : List Block}
    (g : Covers s (P++Q)) (k : Covers l P) (h : Routes s (P++Q)) (many : 2 ≤ l.card) :
    s.card ≤ l.card + 5*Q.length ∧
    (s.card = l.card + 5*Q.length → Branches l P →
      ∃ R : List Block, (P++Q).Perm R ∧ Branches s R) := by
  by_cases done : Q = []
  · subst Q
    rw [List.append_nil] at g ⊢
    rw [g.equal k]
    exact ⟨by simp,fun _ t => ⟨_,List.Perm.refl _,t⟩⟩
  obtain ⟨b,hb,meet⟩ := touching g k h (card_pos.mp (by omega)) done
  have p := List.perm_cons_erase hb
  have count : Q.length = (Q.erase b).length + 1 := p.length_eq
  have swap : (P++Q).Perm ((P++[b])++Q.erase b) := by
    rw [List.append_assoc,List.singleton_append]
    exact p.append_left _
  have overlap := card_pos.mpr meet
  have size := card_union_add_card_inter l b.sites
  rw [b.card] at size
  have two : 2 ≤ (l ∪ b.sites).card :=
    many.trans (card_le_card subset_union_left)
  obtain ⟨up,z⟩ := expand (g.exchange swap) (k.snoc b) (h.exchange swap) two
  refine ⟨by omega,?_⟩

  intro sharp old
  obtain ⟨v,t⟩ := card_eq_one.mp (show (l ∩ b.sites).card = 1 by omega)
  have d : Divide (l ∪ b.sites) l b.sites v := ⟨rfl,t,many,by rw [b.card];decide⟩
  obtain ⟨R,perm,u⟩ := z (by omega) (.glue d old (.one b))
  exact ⟨R,swap.trans perm,u⟩
termination_by Q.length
decreasing_by omega

theorem Incidence.begin_with (h : Incidence s P) (hb : b ∈ P) :
    ∃ R : List Block, P.Perm R ∧ Branches s R ∧ ∃ A, Layout s A R := by
  have perm : P.Perm ([b]++P.erase b) := List.perm_cons_erase hb
  have c := expand (h.cover.exchange perm) (Branches.one b).cover
    (h.paths.exchange perm) (by rw [b.card];decide)
  have cnt : P.length = (P.erase b).length + 1 := perm.length_eq
  have e := h.rank
  obtain ⟨R,p,t⟩ := c.2 (by rw [b.card];omega) (.one b)
  exact ⟨R,perm.trans p,t,t.accept (h.paths.exchange (perm.trans p))⟩

theorem Incidence.nonempty (h : Incidence s P) : P ≠ [] := by
  rintro rfl
  have eq : s = ∅ := h.cover.equal (by simp [Covers])
  have k := h.rank
  simp [eq] at k

theorem Incidence.built (h : Incidence s P) : Built s := by
  obtain ⟨_,hb⟩ := List.exists_mem_of_ne_nil P h.nonempty
  obtain ⟨_,_,_,_,ready⟩ := h.begin_with hb
  exact ⟨_,_,ready⟩

theorem incidence_iff : Built s ↔ ∃ P, Incidence s P := by
  constructor
  · rintro ⟨_,_,g⟩
    exact ⟨_,g.incidence⟩
  rintro ⟨_,h⟩
  exact h.built

theorem Incidence.optimal (h : Incidence s P) :
    Network s (P.flatMap Block.rods) ∧ weight dist (P.flatMap Block.rods) = steiner dist s := by
  obtain ⟨_,hb⟩ := List.exists_mem_of_ne_nil P h.nonempty
  obtain ⟨_,p,_,_,ready⟩ := h.begin_with hb
  have q := p.flatMap_right Block.rods
  exact ⟨ready.network.perm q.symm,(weight_perm dist q).trans ready.realize⟩

theorem Atomic.incidence (atom : Atomic) (two : 2 ≤ s.card) :
    Exact s ↔ ∃ P, Incidence s P := (atom.characterization two).trans incidence_iff

end Assembly

end
end Oct.Lattice
