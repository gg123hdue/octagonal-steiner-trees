import OctDirectSplitSide

/-! A marked branching point is an exact split of the existing list.
The parts retain the original endpoints and edge orientations. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Marked Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K L R : Net} {x : Plane}

namespace Split

theorem cut_lists (h : Live s K) (deg : 2 ≤ (neighbours K x).card) :
    ∃ L R : Net, K.Perm (L++R) ∧ nodes L ∩ nodes R = {x} := by
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp deg
  obtain ⟨e,he,ends⟩ : ∃ e ∈ K, e = (x,y) ∨ e = (y,x) := by
    rcases mem_neighbours.mp hy with m|m
    · exact ⟨_,m,.inl rfl⟩
    exact ⟨_,m,.inr rfl⟩
  let W := K.erase e
  let P := Linked W x
  have pm : K.Perm (e::W) := List.perm_cons_erase he
  have px : P x := Linked.self _ _
  have ny : ¬ P y := by
    have k := (h.perm pm).opens
    rcases ends with rfl|rfl
    · exact k
    exact fun l => k l.symm
  have stays (u : Plane × Plane) (hu : u ∈ W) : P u.1 ↔ P u.2 := by
    have l := linked_edge (x:=u.1) (y:=u.2) hu
    exact ⟨fun a => a.trans l,fun b => b.trans l.symm⟩
  let L := W.filter (fun u => decide (P u.1))
  let D := W.filter (fun u => !decide (P u.1))
  have perm : W.Perm (L++D) := (List.filter_append_perm _ W).symm
  have rev : (L++D).Perm (D++L) := List.perm_append_comm
  have both : K.Perm (L++(e::D)) := by
    have r : K.Perm ((e::D)++L) := pm.trans ((perm.trans rev).cons e)
    exact r.trans List.perm_append_comm
  have outside (i : Plane) (hi : i ∈ nodes L) : P i := by
    obtain ⟨u,m,d⟩ := mem_nodes.mp hi
    obtain ⟨k,t⟩ := List.mem_filter.mp m
    have a : P u.1 := of_decide_eq_true t
    rcases d with rfl|rfl
    · exact a
    exact (stays _ k).mp a
  have other (i : Plane) (hi : i ∈ nodes (e::D)) (p : P i) : i = x := by
    obtain ⟨u,m,d⟩ := mem_nodes.mp hi
    rcases List.mem_cons.mp m with rfl|sub
    · rcases ends with rfl|rfl <;> rcases d with rfl|rfl <;> first | rfl | exact (ny p).elim
    obtain ⟨k,t⟩ := List.mem_filter.mp sub
    have bad : ¬ P u.1 := by simpa using t
    rcases d with rfl|rfl
    · exact (bad p).elim
    exact (bad ((stays _ k).mpr p)).elim
  have xr : x ∈ nodes (e::D) := by
    exact mem_nodes.mpr ⟨e,List.mem_cons_self,by rcases ends with rfl|rfl <;> simp⟩
  have xl : x ∈ nodes L := by
    have member {u : Plane × Plane} (k : u ∈ K) (nx : x = u.1 ∨ x = u.2)
        (uz : z = u.1 ∨ z = u.2) : x ∈ nodes L := by
      have sub := (List.mem_cons.mp (pm.mem_iff.mp k)).resolve_left
        (show u ≠ e by
          intro eq
          subst u
          have zx : z ≠ x := by intro a;exact h.noLoop x (a ▸ hz)
          rcases ends with rfl|rfl <;> simp [zx,ne.symm] at uz)
      have a : P u.1 := by
        rcases nx with n|n
        · rwa [← n]
        exact (stays _ sub).mpr (n ▸ px)
      exact mem_nodes.mpr ⟨u,List.mem_filter.mpr ⟨sub,decide_eq_true a⟩,nx⟩
    rcases mem_neighbours.mp hz with q|q
    · exact member q (.inl rfl) (.inr rfl)
    exact member q (.inr rfl) (.inl rfl)
  refine ⟨L,e::D,both,?_⟩
  ext i
  rw [mem_inter,mem_singleton]
  exact ⟨fun k => other i k.2 (outside _ k.1),by rintro rfl;exact ⟨xl,xr⟩⟩

end Split

/-- The stronger version also records the intersection of the full node sets. -/
theorem pruned_split_nodes (h : Pruned s K) (many : 2 ≤ s.card) (mark : x ∈ s)
    (deg : 2 ≤ (neighbours K x).card) :
    ∃ (A B : Finset Plane) (L R : Net), K.Perm (L++R) ∧ A ∪ B = s ∧ A ∩ B = {x} ∧
      2 ≤ A.card ∧ 2 ≤ B.card ∧ A.card < s.card ∧ B.card < s.card ∧
      Pruned A L ∧ Pruned B R ∧ nodes L ∩ nodes R = {x} := by
  obtain ⟨L,R,pm,joint⟩ := Split.cut_lists h.toLive deg
  let A := s ∩ nodes L
  let B := s ∩ nodes R
  have joint' : nodes R ∩ nodes L = {x} := by rw [inter_comm,joint]
  have cover : A ∪ B = s := by
    apply Finset.Subset.antisymm (union_subset inter_subset_left inter_subset_left)
    intro i hi
    obtain ⟨e,he,t⟩ := mem_nodes.mp (h.toLive.marks many hi)
    rcases List.mem_append.mp (pm.mem_iff.mp he) with k|k
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hi,mem_nodes.mpr ⟨_,k,t⟩⟩))
    exact mem_union.mpr (.inr (mem_inter.mpr ⟨hi,mem_nodes.mpr ⟨_,k,t⟩⟩))
  obtain ⟨xl,xr⟩ := mem_inter.mp (show x ∈ nodes L ∩ nodes R by rw [joint];simp)
  have xa : x ∈ A := mem_inter.mpr ⟨mark,xl⟩
  have xb : x ∈ B := mem_inter.mpr ⟨mark,xr⟩
  have meet : A ∩ B = {x} := by
    have eq : A ∩ B = s ∩ (nodes L ∩ nodes R) := by ext;simp [A,B,and_left_comm]
    rw [eq,joint,inter_eq_right.mpr (singleton_subset_iff.mpr mark)]
  have flip := pm.trans List.perm_append_comm
  have l : Network A L := fun _ hi _ hj =>
    Split.part_net h.toLive.connected pm joint _ (mem_inter.mp hi).2 _ (mem_inter.mp hj).2
  have r : Network B R := fun _ hi _ hj =>
    Split.part_net h.toLive.connected flip joint' _ (mem_inter.mp hi).2 _ (mem_inter.mp hj).2
  have la := Split.side_choice h.toLive pm cover xa xb l r
  have rb := Split.side_choice h.toLive flip (union_comm B A |>.trans cover) xb xa r l
  have ma := Split.side_many la xl
  have mb := Split.side_many rb xr
  have sizes := card_union_add_card_inter A B
  rw [cover,meet,card_singleton] at sizes
  exact ⟨A,B,L,R,pm,cover,meet,ma,mb,by omega,by omega,
    Split.prune_side h pm joint mark la,Split.prune_side h flip joint' mark rb,joint⟩

theorem pruned_split (h : Pruned s K) (many : 2 ≤ s.card) (mark : x ∈ s)
    (deg : 2 ≤ (neighbours K x).card) :
    ∃ (A B : Finset Plane) (L R : Net), K.Perm (L++R) ∧ A ∪ B = s ∧ A ∩ B = {x} ∧
      2 ≤ A.card ∧ 2 ≤ B.card ∧ A.card < s.card ∧ B.card < s.card ∧
      Pruned A L ∧ Pruned B R := by
  obtain ⟨A,B,L,R,p,u,j,m,n,a,b,l,r,_⟩ := pruned_split_nodes h many mark deg
  exact ⟨A,B,L,R,p,u,j,m,n,a,b,l,r⟩

end Oct.Direct

#print axioms Oct.Direct.pruned_split
#print axioms Oct.Direct.pruned_split_nodes
