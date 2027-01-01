import OctFirm
import OctLatticePaths

/-! Counting the shared sites of two incident blocks by expanding
a connected prefix of the incidence tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Firm
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane}

theorem two_prefix (h : Incidence s P) (ma : a ∈ P) (mb : b ∈ P) (ne : a ≠ b)
    (ax : x ∈ a.sites) (bx : x ∈ b.sites) :
    ∃ R : List Block, P.Perm ([a,b]++R) ∧
      (a.sites ∩ b.sites).card ≤ 1 ∧
      ∀ c ∈ R, ((a.sites ∪ b.sites) ∩ c.sites).card ≤ 1 := by
  classical
  have initial := List.perm_cons_erase ma
  have left := (List.mem_cons.mp (initial.mem_iff.mp mb)).resolve_left ne.symm
  have start := initial.trans ((List.perm_cons_erase left).cons a)
  let L := (P.erase a).erase b
  have cover : Covers (a.sites ∪ b.sites) [a,b] := (Branches.one a).cover.snoc b
  have large : 2 ≤ (a.sites ∪ b.sites).card :=
    le_trans (show 2 ≤ a.sites.card by rw [a.card];norm_num) (card_le_card subset_union_left)
  have rank := h.rank
  have len : P.length=2+L.length := by
    have m := start.length_eq
    change P.length=(a::b::L).length at m
    simp at m
    omega
  have bound := (Assembly.expand (P:=[a,b]) (Q:=L) (h.cover.exchange start) cover
    (h.paths.exchange start) large).1
  have both := card_union_add_card_inter a.sites b.sites
  rw [a.card,b.card] at both
  have common := card_pos.mpr (show (a.sites ∩ b.sites).Nonempty from ⟨x,mem_inter.mpr ⟨ax,bx⟩⟩)
  refine ⟨L,start,by omega,?_⟩
  intro c mc
  have pre : P.Perm ([a,b,c]++L.erase c) := start.trans (((List.perm_cons_erase mc).cons b).cons a)
  have upper := (Assembly.expand (P:=[a,b,c]) (Q:=L.erase c) (h.cover.exchange pre) (cover.snoc c)
    (h.paths.exchange pre) (large.trans (card_le_card subset_union_left))).1
  have len' : L.length=(L.erase c).length+1 := (List.perm_cons_erase mc).length_eq
  have ca := card_union_add_card_inter (a.sites ∪ b.sites) c.sites
  rw [c.card] at ca
  omega

theorem count_pair (h : Incidence s P) (ma : a ∈ P) (mb : b ∈ P) (ne : a ≠ b)
    {U V : Finset Plane} (ua : U ⊆ a.sites) (vb : V ⊆ b.sites) (xu : x ∈ U) (xv : x ∈ V)
    (hu : ∀ y ∈ U, ¬ Leaf P y) (hv : ∀ y ∈ V, ¬ Leaf P y) :
    U.card + V.card ≤ P.length := by
  classical
  obtain ⟨R,perm,joint,off⟩ := two_prefix h ma mb ne (ua xu) (vb xv)
  have coincides (z : Plane) (m : z ∈ a.sites) (n : z ∈ b.sites) : z=x :=
    card_le_one.mp joint _ (mem_inter.mpr ⟨m,n⟩) _ (mem_inter.mpr ⟨ua xu,vb xv⟩)
  let W := (U ∪ V).erase x
  have found (y : Plane) (my : y ∈ W) : ∃ c ∈ R, y ∈ c.sites := by
    obtain ⟨different,together⟩ := mem_erase.mp my
    by_contra! bad
    have yes {c : Block} (mc : c ∈ P) (yc : y ∈ c.sites) : c=a ∨ c=b := by
      have val := perm.mem_iff.mp mc
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at val
      exact val.resolve_right (fun k => bad _ k yc)
    have free : Leaf P y := by
      intro c mc yc d md yd
      rcases yes mc yc with rfl|rfl <;> rcases yes md yd with rfl|rfl
      · rfl
      · exact (different (coincides _ yc yd)).elim
      · exact (different (coincides _ yd yc)).elim
      rfl
    exact (mem_union.mp together).elim (fun e => hu _ e free) (fun e => hv _ e free)
  let _ : Nonempty Block := ⟨a⟩
  choose! f mf hit using found
  have sub : W ⊆ a.sites ∪ b.sites := (erase_subset _ _).trans (union_subset_union ua vb)
  have bound : W.card ≤ R.toFinset.card := by
    apply card_le_card_of_injOn f
    · exact fun y my => List.mem_toFinset.mpr (mf y my)
    intro y my z mz eq
    have same := hit z mz
    rw [← eq] at same
    exact card_le_one.mp (off _ (mf y my)) _ (mem_inter.mpr ⟨sub my,hit y my⟩)
      _ (mem_inter.mpr ⟨sub mz,same⟩)
  have small := bound.trans R.toFinset_card_le
  have first := (card_le_card (inter_subset_inter ua vb)).trans joint
  have size := card_union_add_card_inter U V
  have change : W.card = (U ∪ V).card-1 := card_erase_of_mem (mem_union_left V xu)
  have len := perm.length_eq
  rw [List.length_append] at len
  simp only [List.length_cons,List.length_nil] at len
  omega

end Oct.Firm
#print axioms Oct.Firm.count_pair
