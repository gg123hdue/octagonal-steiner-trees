import OctDirectReduced
import MarkedBranchCut

/-! Splitting a lexicographic minimizer at a marked cut vertex preserves
both minimalities, all positive edges, and the degrees off the marks. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Marked Finset Motion.PlaneLift
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s A B : Finset Plane} {K L R : Net} {x : Plane}

namespace Split

theorem part_net (h : Network (nodes K) K) (pm : K.Perm (L++R))
    (joint : nodes L ∩ nodes R = {x}) : Network (nodes L) L := by
  intro i hi j hj P good
  let T := fun v => if v ∈ nodes L then P v else P x
  have step : ∀ e ∈ K, T e.1 ↔ T e.2 := by
    intro e he
    rcases List.mem_append.mp (pm.mem_iff.mp he) with m|m
    · obtain ⟨u,v⟩ := touches _ m
      simpa only [T,ite_eq_left u,ite_eq_left v] using good _ m
    have ext (z : Plane) (hz : z ∈ nodes R) : T z = P x := by
      unfold T
      split
      · rename_i k
        have one := mem_inter.mpr ⟨k,hz⟩
        rw [joint,mem_singleton] at one
        exact congrArg P one
      rfl
    rw [ext _ (touches _ m).1,ext _ (touches _ m).2]
  have sub : nodes L ⊆ nodes K := by
    intro z hz
    obtain ⟨e,he,d⟩ := mem_nodes.mp hz
    exact mem_nodes.mpr ⟨e,pm.mem_iff.mpr (List.mem_append_left _ he),d⟩
  simpa only [T,ite_eq_left hi,ite_eq_left hj] using h _ (sub hi) _ (sub hj) T step

theorem combine (cover : A ∪ B = s) (xa : x ∈ A) (xb : x ∈ B)
    (l : Network A L) (r : Network B R) : Network s (L++R) := by
  have link (i : Plane) (hi : i ∈ s) : Linked (L++R) x i := by
    rw [← cover,mem_union] at hi
    rcases hi with u|u
    · exact (l _ xa _ u).mono (fun _ h => List.mem_append_left _ h)
    exact (r _ xb _ u).mono (fun _ h => List.mem_append_right _ h)
  exact fun _ hi _ hj => (link _ hi).symm.trans (link _ hj)

theorem side_choice (h : Live s K) (pm : K.Perm (L++R))
    (cover : A ∪ B = s) (xa : x ∈ A) (xb : x ∈ B)
    (l : Network A L) (r : Network B R) : Live A L := by
  have k (W : Net) (hw : Network A W) : weight dist L ≤ weight dist W := by
    have p := h.primary.trans_le (steiner_le travel (combine cover xa xb hw r))
    rwa [weight_perm dist pm,weight_append,weight_append,add_le_add_iff_right] at p
  have opt : weight dist L = steiner dist A := by
    obtain ⟨_,sub,t,_⟩ := plane_attains A
    obtain ⟨W,n,c⟩ := tree_network t
    exact le_antisymm ((k W (fun _ hi _ hj => n _ (sub hi) _ (sub hj))).trans_eq c)
      (steiner_le travel l)
  refine ⟨⟨l,opt,?_⟩,fun _ he => h.distinct (pm.mem_iff.mpr (List.mem_append_left _ he))⟩
  intro W hw w
  have b := h.secondary _ (combine cover xa xb hw r) (by
    rw [← h.primary,weight_perm dist pm,weight_append,weight_append,w,opt])
  rwa [weight_perm chord pm,weight_append,weight_append,add_le_add_iff_right] at b

theorem side_many (h : Live A L) (nx : x ∈ nodes L) : 2 ≤ A.card := by
  by_contra! low
  have empty : Network A [] := by
    intro a ha b hb
    rw [card_le_one.mp (by omega : A.card ≤ 1) _ ha _ hb]
    exact Linked.self _ _
  have bound := h.primary.trans_le (steiner_le travel empty)
  obtain ⟨e,he,_⟩ := mem_nodes.mp nx
  rw [weight_nil,weight_perm dist (List.perm_cons_erase he),weight_cons] at bound
  exact (add_pos_of_pos_of_nonneg (dist_pos.mpr (h.distinct he))
    (travel.nonneg _)).not_ge bound

theorem prune_side (h : Pruned s K) (pm : K.Perm (L++R)) (joint : nodes L ∩ nodes R = {x})
    (xs : x ∈ s) (live : Live (s ∩ nodes L) L) : Pruned (s ∩ nodes L) L := by
  refine ⟨live,?_⟩
  intro z hz out
  have unmarked : z ∉ s := fun m => out (mem_inter.mpr ⟨m,hz⟩)
  have no : z ∉ nodes R := by
    intro r
    have k := mem_inter.mpr ⟨hz,r⟩
    rw [joint,mem_singleton] at k
    exact unmarked (k ▸ xs)
  obtain ⟨e,he,d⟩ := mem_nodes.mp hz
  have low := h.fork z (mem_nodes.mpr ⟨e,pm.mem_iff.mpr (List.mem_append_left _ he),d⟩) unmarked
  refine low.trans (card_le_card ?_)
  intro i hi
  rw [mem_neighbours] at hi ⊢
  rcases hi with u|u
  · exact .inl ((List.mem_append.mp (pm.mem_iff.mp u)).resolve_right (fun r => no (touches _ r).1))
  exact .inr ((List.mem_append.mp (pm.mem_iff.mp u)).resolve_right (fun r => no (touches _ r).2))

end Split
end Oct.Direct
