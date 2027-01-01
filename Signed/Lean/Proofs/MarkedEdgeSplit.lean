import MarkedBranchCut
import OctSmoothCost

/-!
A shortest-path cut at a label. A side having only the cutting label
forces the corresponding endpoint to be that label and forces the side
to be empty by the minimal edge count. In all other cases the two sides
are an actual split of the original mark set.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical
variable {X I : Type} {d : X → X → ℝ} {A : Finset X}
  {K L R : List (X × X)} {x y z : X} {s : Finset I} {label : I → X}

theorem Optimal.thin (h : Optimal d A ((x,y)::K)) (pos : ∀ x y, x ≠ y → 0 < d x y)
    (pm : K.Perm (L ++ R)) (on : d x z + d z y = d x y)
    (net : Network A ((y,z)::R)) : z=x ∧ L=[] := by
  have sum : weight d ((x,y)::K) = d x z + weight d L + weight d ((y,z)::R) := by
    simp only [weight_cons,weight_perm d pm,weight_append,h.travel.sym y z]
    linarith
  have nn := h.travel.nonneg L
  have k := h.travel.nn x z
  have upper := h.compare net
  have len := h.few _ net (by linarith only [sum,k,nn])
  have eq := pm.length_eq
  rw [List.length_append] at eq
  simp only [List.length_cons] at len
  refine ⟨?_,List.length_eq_zero_iff.mp (by omega)⟩
  by_contra ne
  have strict := pos x z (Ne.symm ne)
  linarith only [strict,nn,upper,sum]

variable [DecidableEq I] [DecidableEq X]

theorem Optimal.label_split (h : Optimal d (s.image label) ((x,y)::K))
    (pos : ∀ x y, x ≠ y → 0 < d x y) (uncut : Extremal.Uncut d label s)
    (i : I) (on : d x (label i) + d (label i) y = d x y) :
    (label i=x ∧ ∀ e ∈ K, ¬ inc x e) ∨ (label i=y ∧ ∀ e ∈ K, ¬ inc y e) := by
  obtain ⟨P,L,R,pm,l,r⟩ := h.branches (pos x y (h.distinct (e:=(x,y)) List.mem_cons_self))
  let U := insert i (s.filter fun j => P (label j))
  let W := insert i (s.filter fun j => ¬ P (label j))
  have iu : i ∈ U := mem_insert_self _ _
  have iw : i ∈ W := mem_insert_self _ _
  by_cases u : 2 ≤ U.card
  · by_cases w : 2 ≤ W.card
    · have cut : Extremal.Split s i U W := by
        refine ⟨?_,?_,u,w⟩ <;> ext j <;>
          simp only [U,W,mem_union,mem_inter,mem_insert,mem_filter,mem_singleton] <;> grind
      have low := uncut cut
      have nl : Network (U.image label) ((x,label i)::L) := by
        apply l.joins
        intro a ha
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
        rcases mem_insert.mp hj with rfl|m
        · exact Or.inl rfl
        · obtain ⟨k,t⟩ := mem_filter.mp m
          exact Or.inr ⟨mem_image_of_mem _ k,t⟩
      have nr : Network (W.image label) ((y,label i)::R) := by
        apply r.joins
        intro a ha
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
        rcases mem_insert.mp hj with rfl|m
        · exact Or.inl rfl
        · obtain ⟨k,t⟩ := mem_filter.mp m
          exact Or.inr ⟨mem_image_of_mem _ k,t⟩
      have cost := add_le_add (steiner_le h.travel nl) (steiner_le h.travel nr)
      have total := h.cost
      simp only [weight_cons,weight_perm d pm,weight_append,h.travel.sym y (label i)] at cost total
      linarith
    · right
      have nl : Network (s.image label) ((x,label i)::L) := by
        apply l.joins
        intro a ha
        by_cases k : P a
        · exact Or.inr ⟨ha,k⟩
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
        have eq := card_le_one.mp (show W.card ≤ 1 by omega)
          j (mem_insert_of_mem (mem_filter.mpr ⟨hj,k⟩)) i iw
        exact Or.inl (congrArg label eq)
      have on' : d y (label i) + d (label i) x = d y x := by
        rw [h.travel.sym y (label i),h.travel.sym (label i) x,add_comm,on,h.travel.sym]
      obtain ⟨eq,rfl⟩ := h.swap.thin pos (pm.trans List.perm_append_comm) on' nl
      refine ⟨eq,?_⟩
      intro e he incd
      have el : e ∈ L := by simpa using pm.mem_iff.mp he
      obtain ⟨a,b⟩ := l.side e el
      rcases incd with h|h
      · exact r.starts (h.symm ▸ a)
      · exact r.starts (h.symm ▸ b)
  · left
    have nr : Network (s.image label) ((y,label i)::R) := by
      apply r.joins
      intro a ha
      by_cases k : P a
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
        have eq := card_le_one.mp (show U.card ≤ 1 by omega)
          j (mem_insert_of_mem (mem_filter.mpr ⟨hj,k⟩)) i iu
        exact Or.inl (congrArg label eq)
      · exact Or.inr ⟨ha,k⟩
    obtain ⟨eq,rfl⟩ := h.thin pos pm on nr
    refine ⟨eq,?_⟩
    intro e he incd
    have er : e ∈ R := by simpa using pm.mem_iff.mp he
    obtain ⟨a,b⟩ := r.side e er
    rcases incd with h|h
    · exact a (h ▸ l.starts)
    · exact b (h ▸ l.starts)

end Oct.Marked
