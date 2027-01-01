import BridgeMinimal
import MarkedBranchCut
import OctSmoothCost
/-! A positive edge in a shortest network with arbitrary zero loops cuts off two sides. In an uncut disk no label can split that edge or meet two such edges. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked Finset
open scoped Classical


namespace Least
variable {X I : Type} {d : X → X → ℝ} {A : Finset X}
  {K L R : List (X × X)} {x y z : X} {e f : X × X}

theorem swap (h : Least d A ((x,y)::K)) : Least d A ((y,x)::K) := by
  refine ⟨h.travel,?_,?_⟩
  · intro a ha b hb P lim
    apply h.covers _ ha _ hb P
    intro i hi
    rcases List.mem_cons.mp hi with rfl|he
    · exact (lim _ List.mem_cons_self).symm
    · exact lim _ (List.mem_cons_of_mem _ he)
  · rw [weight_cons]
    exact le_trans (le_of_eq (congrArg (· + weight d K) (h.travel.sym y x))) h.minimum

theorem branches (h : Least d A ((x,y)::K)) (pos : 0 < d x y) :
    ∃ P : X → Prop, ∃ L R, K.Perm (L ++ R) ∧
       Marked.Branch A x P L ∧ Marked.Branch A y (fun z => ¬ P z) R := by
  let P : X → Prop := Linked K x
  have a : P x := Linked.self _ _
  have b : ¬ P y := h.indispensable pos
  obtain ⟨i,hi,j,hj,u,v⟩ := h.cut pos
  have left : ∃ i ∈ A, P i := ⟨i,hi,u⟩
  have right : ∃ i ∈ A, ¬ P i := ⟨j,hj,fun k => b (k.trans v.symm)⟩
  let L := K.filter (fun f => decide (P f.1))
  let R := K.filter (fun f => !decide (P f.1))
  have perm : K.Perm (L ++ R) := (List.filter_append_perm _ K).symm
  have l (e) (he : e ∈ L) : P e.1 ∧ P e.2 := by
    obtain ⟨k,s⟩ := List.mem_filter.mp he
    have k' : P e.1 := of_decide_eq_true s
    exact ⟨k',k'.trans (linked_edge k)⟩
  have r (e) (he : e ∈ R) : ¬ P e.1 ∧ ¬ P e.2 := by
    obtain ⟨k,s⟩ := List.mem_filter.mp he
    have k' : ¬ P e.1 := by simpa using s
    exact ⟨k',fun z => k' (z.trans (linked_edge k).symm)⟩
  exact ⟨P,L,R,perm,Marked.Branch.of_cut h.covers a b perm l r left right,
    Marked.Branch.of_cut (P:=fun i => ¬ P i) h.swap.covers b (not_not.mpr a)
      (perm.trans List.perm_append_comm) r (by simpa using l) right (by simpa using left)⟩

private theorem thin (h : Least d A ((x,y)::K)) (pos : ∀ x y, x ≠ y → 0 < d x y)
    (pm : K.Perm (L ++ R)) (on : d x z + d z y = d x y)
    (net : Network A ((y,z)::R)) : z=x ∧ ∀ e ∈ L, d e.1 e.2 = 0 := by
  have sum : weight d ((x,y)::K) = d x z + weight d L + weight d ((y,z)::R) := by
    simp only [weight_cons,weight_perm d pm,weight_append,h.travel.sym y z]
    linarith
  have nn := h.travel.nonneg L
  have k := h.travel.nn x z
  have upper := h.minimum.trans (steiner_le h.travel net)
  constructor
  · by_contra ne
    have strict := pos x z (Ne.symm ne)
    linarith only [strict,nn,upper,sum]
  · intro e he
    have cost := weight_perm d (List.perm_cons_erase he)
    rw [weight_cons] at cost
    linarith [h.travel.nonneg (L.erase e),h.travel.nn e.1 e.2]

variable [DecidableEq I] [DecidableEq X] {s : Finset I} {label : I → X}

private theorem thin_side {P : X → Prop} (h : Least d (s.image label) ((x,y)::K))
    (pos : ∀ x y, x ≠ y → 0 < d x y)
    (pm : K.Perm (L ++ R)) (left : Marked.Branch (s.image label) x P L)
    (right : Marked.Branch (s.image label) y (fun t => ¬ P t) R)
    (i : I) (on : d x (label i) + d (label i) y = d x y)
    (one : (insert i (s.filter fun j => P (label j))).card ≤ 1) :
    label i=x ∧ ∀ e ∈ K, 0 < d e.1 e.2 → ¬ inc x e := by
  have net : Network (s.image label) ((y,label i)::R) := by
    apply right.joins
    intro a ha
    by_cases k : P a
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      have eq := card_le_one.mp one j (mem_insert_of_mem (mem_filter.mpr ⟨hj,k⟩))
        i (mem_insert_self _ _)
      exact Or.inl (congrArg label eq)
    · exact Or.inr ⟨ha,k⟩
  obtain ⟨eq,nz⟩ := h.thin pos pm on net
  refine ⟨eq,?_⟩
  intro e he pe incidence
  rcases List.mem_append.mp (pm.mem_iff.mp he) with l|r
  · exact pe.ne' (nz _ l)
  · obtain ⟨a,b⟩ := right.side _ r
    rcases incidence with t|t
    · exact a (t ▸ left.starts)
    · exact b (t ▸ left.starts)

private theorem joined_side {P : X → Prop}
    (left : Marked.Branch (s.image label) x P L) (i : I) :
    Network ((insert i (s.filter fun j => P (label j))).image label) ((x,label i)::L) := by
  apply left.joins
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  rcases mem_insert.mp hj with rfl|m
  · exact Or.inl rfl
  · obtain ⟨k,t⟩ := mem_filter.mp m
    exact Or.inr ⟨mem_image_of_mem _ k,t⟩

theorem label_cut (h : Least d (s.image label) ((x,y)::K))
    (edge : 0 < d x y) (pos : ∀ x y, x ≠ y → 0 < d x y)
    (uncut : Extremal.Uncut d label s)
    (i : I) (on : d x (label i) + d (label i) y = d x y) :
    (label i=x ∧ ∀ e ∈ K, 0 < d e.1 e.2 → ¬ inc x e) ∨
    (label i=y ∧ ∀ e ∈ K, 0 < d e.1 e.2 → ¬ inc y e) := by
  obtain ⟨P,L,R,pm,l,r⟩ := h.branches edge
  let U := insert i (s.filter fun j => P (label j))
  let V := insert i (@Finset.filter I (fun j => ¬ P (label j))
    (fun _ => Classical.propDecidable _) s)
  by_cases a : 2 ≤ U.card
  case neg => exact .inl (h.thin_side pos pm l r i on (show U.card ≤ 1 by omega))
  by_cases b : 2 ≤ V.card
  case neg =>
    have on' : d y (label i) + d (label i) x = d y x := by
      rw [h.travel.sym y (label i),h.travel.sym (label i) x,add_comm,on,h.travel.sym]
    exact .inr (h.swap.thin_side pos (pm.trans List.perm_append_comm) r
      (by simpa using l) i on' (show V.card ≤ 1 by omega))
  have cut : Extremal.Split s i U V := by
    refine ⟨?_,?_,a,b⟩ <;> ext j <;>
      simp only [U,V,mem_union,mem_inter,mem_insert,mem_filter,mem_singleton] <;> grind
  have cost := add_le_add (steiner_le h.travel (joined_side l i))
    (steiner_le h.travel (joined_side r i))
  have contradiction := h.minimum.trans_lt ((uncut cut).trans_le cost)
  simp only [weight_cons,weight_perm d pm,weight_append,h.travel.sym y (label i)] at contradiction
  linarith

end Least

end Oct.Bridge.Rooted
