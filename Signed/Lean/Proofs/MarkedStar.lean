import MarkedCarrier

/-!
Stellar subdivision at a face s (a whole triangle or a diagonal) inserts
a new vertex v. The construction does not choose which incident triangle
is split. Both are split in the diagonal case.
-/
set_option autoImplicit false
namespace Oct.Marked
open Finset

variable {V : Type*} [DecidableEq V] {T : Complex V} {a b e s : Finset V} {v : V}

def splitAt (T : Complex V) (s : Finset V) (v : V) : Complex V :=
  T.biUnion fun a => if s ⊆ a then s.image (fun i => insert v (a.erase i)) else {a}

theorem mem_split :
    b ∈ splitAt T s v ↔ ∃ a ∈ T,
    (¬ s ⊆ a ∧ b=a) ∨ (s ⊆ a ∧ ∃ i ∈ s, b=insert v (a.erase i)) := by
  rw [splitAt,mem_biUnion]
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  by_cases h : s ⊆ t
  · simp [h,eq_comm]
  · simp [h]

theorem split_keeps (ha : a ∈ T) (hs : ¬ s ⊆ a) : a ∈ splitAt T s v :=
  mem_split.mpr ⟨a,ha,Or.inl ⟨hs,rfl⟩⟩

theorem split_makes (ha : a ∈ T) (hs : s ⊆ a) {i : V} (hi : i ∈ s) :
    insert v (a.erase i) ∈ splitAt T s v :=
  mem_split.mpr ⟨a,ha,Or.inr ⟨hs,i,hi,rfl⟩⟩

theorem split_vertices (hs : 2 ≤ s.card) (had : ∃ a ∈ T, s ⊆ a) :
    vertices (splitAt T s v) = insert v (vertices T) := by
  ext x
  rw [mem_vertices,mem_insert,mem_vertices]
  constructor
  · rintro ⟨b,hb,hx⟩
    obtain ⟨a,ha,h⟩ := mem_split.mp hb
    rcases h with ⟨_,rfl⟩|⟨_,i,_,rfl⟩
    · exact Or.inr ⟨_,ha,hx⟩
    · exact (mem_insert.mp hx).imp_right (fun h => ⟨_,ha,mem_of_mem_erase h⟩)
  · rintro (rfl|⟨a,ha,hx⟩)
    · obtain ⟨a,ha,sub⟩ := had
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
      exact ⟨_,split_makes ha sub hi,mem_insert_self _ _⟩
    · by_cases sub : s ⊆ a
      · obtain ⟨i,hi,ne⟩ : ∃ i ∈ s, x ≠ i := by
          by_contra! h
          have hc : s.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
            (h _ hi).symm.trans (h _ hj)
          omega
        exact ⟨_,split_makes ha sub hi,mem_insert_of_mem (mem_erase.mpr ⟨ne,hx⟩)⟩
      · exact ⟨_,split_keeps ha sub,hx⟩

theorem TriMesh.split_size (g : TriMesh T) (hv : v ∉ vertices T) (hb : b ∈ splitAt T s v) :
    b.card=3 := by
  obtain ⟨a,ha,h⟩ := mem_split.mp hb
  rcases h with ⟨_,rfl⟩|⟨sub,i,hi,rfl⟩
  · exact g.size _ ha
  · have hn : v ∉ a.erase i := fun h => hv (in_vertices ha (mem_of_mem_erase h))
    rw [card_insert_of_notMem hn,card_erase_of_mem (sub hi),g.size a ha]

/-- If the edge does not use v its incident triangles are deterministic
functions of the old incident triangles. -/
theorem TriMesh.old_edge (g : TriMesh T) (he : e.card=2)
    (ev : v ∉ e) (hb : b ∈ splitAt T s v) (sub : e ⊆ b) :
    ∃ a ∈ T, e ⊆ a ∧ b=(if s ⊆ a then insert v e else a) := by
  obtain ⟨a,ha,h⟩ := mem_split.mp hb
  rcases h with ⟨hn,rfl⟩|⟨hs,i,hi,rfl⟩
  · exact ⟨_,ha,sub,by simp [hn]⟩
  · have hsub : e ⊆ a.erase i := by
      intro t ht
      exact (mem_insert.mp (sub ht)).resolve_left (fun eq => ev (eq ▸ ht))
    have eq : e = a.erase i := eq_of_subset_of_card_le hsub (by
      rw [card_erase_of_mem (hs hi),g.size a ha,he])
    exact ⟨a,ha,hsub.trans (erase_subset _ _),by simp [hs,eq]⟩

/-- A new edge e contains v. The old triangle must contain u=s ∪ (e-v),
and the omitted vertex must be in u minus the surviving endpoint. -/
theorem split_new_edge (hv : v ∉ vertices T) (ev : v ∈ e)
    (hb : b ∈ splitAt T s v) (sub : e ⊆ b) :
    ∃ a ∈ T, s ∪ e.erase v ⊆ a ∧ ∃ i ∈ (s ∪ e.erase v) \ e.erase v,
      b = insert v (a.erase i) := by
  obtain ⟨a,ha,h⟩ := mem_split.mp hb
  rcases h with ⟨_,rfl⟩|⟨hs,i,hi,rfl⟩
  · exact (hv (in_vertices ha (sub ev))).elim
  · have hsub : e.erase v ⊆ a.erase i := by
      intro t ht
      exact (mem_insert.mp (sub (mem_of_mem_erase ht))).resolve_left (mem_erase.mp ht).1
    refine ⟨a,ha,union_subset hs (hsub.trans (erase_subset _ _)),i,
      mem_sdiff.mpr ⟨mem_union_left _ hi,?_⟩,rfl⟩
    intro he
    exact notMem_erase _ _ (hsub he)

theorem TriMesh.split (g : TriMesh T) (hv : v ∉ vertices T) (hs : 2 ≤ s.card) :
    TriMesh (splitAt T s v) := by
  refine ⟨fun _ h => g.split_size hv h,?_⟩
  intro e he a ha b hb c hc ea eb ec
  by_cases ev : v ∈ e
  · obtain ⟨A,hA,uA,i,hi,rfl⟩ := split_new_edge hv ev ha ea
    obtain ⟨B,hB,uB,j,hj,rfl⟩ := split_new_edge hv ev hb eb
    obtain ⟨C,hC,uC,k,hk,rfl⟩ := split_new_edge hv ev hc ec
    let u := s ∪ e.erase v
    let w := u \ e.erase v
    change i ∈ w at hi
    change j ∈ w at hj
    change k ∈ w at hk
    have cs : s.card ≤ u.card := card_le_card subset_union_left
    have cu : u.card ≤ 3 := (card_le_card uA).trans (g.size _ hA).le
    have cw : w.card = u.card - 1 := by
      rw [show w=u \ e.erase v from rfl,card_sdiff_of_subset
        (show e.erase v ⊆ u from subset_union_right),card_erase_of_mem ev,he]
    by_cases h : u.card=2
    · have hw : w.card ≤ 1 := by omega
      have ij := card_le_one.mp hw i hi j hj
      have ik := card_le_one.mp hw i hi k hk
      rcases g.edge u h A hA B hB C hC uA uB uC with h|h|h <;> simp [h,← ij,← ik]
    · have eq (x : Finset V) (hx : x ∈ T) (ux : u ⊆ x) : x=u :=
        (eq_of_subset_of_card_le ux (by rw [g.size _ hx]; omega)).symm
      rw [eq A hA uA,eq B hB uB,eq C hC uC]
      by_cases ij : i=j
      · simp [ij]
      by_cases ik : i=k
      · simp [ik]
      have h1 : (w.erase i).card ≤ 1 := by rw [card_erase_of_mem hi]; omega
      have jk := card_le_one.mp h1 j (mem_erase.mpr ⟨Ne.symm ij,hj⟩)
        k (mem_erase.mpr ⟨Ne.symm ik,hk⟩)
      simp [jk]
  · obtain ⟨A,hA,uA,rfl⟩ := g.old_edge he ev ha ea
    obtain ⟨B,hB,uB,rfl⟩ := g.old_edge he ev hb eb
    obtain ⟨C,hC,uC,rfl⟩ := g.old_edge he ev hc ec
    rcases g.edge e he A hA B hB C hC uA uB uC with h|h|h <;> simp [h]

end Oct.Marked
