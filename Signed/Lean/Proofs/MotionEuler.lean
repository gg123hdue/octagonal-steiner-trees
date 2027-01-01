import MotionCells

/-! Cardinality and the three-clique property of an ear-grown polygon.
The enumeration uses unordered two-element sets, so it does not require
an ordering on the vertex type. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked
namespace Oct.Motion.Number
variable {V : Type} [DecidableEq V] {D : Complex V}
  {a b c i j v : V}

def allEdges (D : Complex V) := D.biUnion (Finset.powersetCard 2)

theorem mem_edges {e : Finset V} : e ∈ allEdges D ↔ e.card = 2 ∧ ∃ f ∈ D, e ⊆ f := by
  simp only [allEdges,Finset.mem_biUnion,Finset.mem_powersetCard]
  grind

theorem pair_edge (h : a ≠ b) : ({a,b} : Finset V) ∈ allEdges D ↔ Edge D a b := by
  rw [mem_edges]
  refine ⟨?_,?_⟩
  · rintro ⟨_,f,hf,sub⟩
    exact ⟨f,hf,sub (by simp),sub (by simp)⟩
  · rintro ⟨f,hf,ha,hb⟩
    exact ⟨by simp [h],f,hf,Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)⟩

theorem tri_pairs (ne : i ≠ v) (nj : j ≠ v) (ij : i ≠ j) :
    Finset.powersetCard 2 ({v,i,j} : Finset V) = {{v,i},{v,j},{i,j}} := by
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro e h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> simp [Finset.mem_powersetCard,ne.symm,nj.symm,ij]
  · have a : ({v,i} : Finset V) ≠ {v,j} := by
      intro h
      have m := h ▸ (show i ∈ ({v,i}:Finset V) by simp)
      simp [ne,ij] at m
    have b : ({v,i} : Finset V) ≠ {i,j} := by
      intro h
      have m := h ▸ (show v ∈ ({v,i}:Finset V) by simp)
      simp [ne.symm,nj.symm] at m
    have c : ({v,j} : Finset V) ≠ {i,j} := by
      intro h
      have m := h ▸ (show v ∈ ({v,j}:Finset V) by simp)
      simp [ne.symm,nj.symm] at m
    simp [Finset.card_powersetCard,ne.symm,nj.symm,ij,a,b,c]

theorem count_edges (h : Polygon D) : (allEdges D).card + 3 = 2 * (vertices D).card := by
  induction h with
  | @start a ha =>
    simp [allEdges,vertices,Finset.card_powersetCard,ha]
  | @ear D f e v _ hf he sub side fresh ih =>
    obtain ⟨i,j,ij,rfl⟩ := Finset.card_eq_two.mp he
    have pair : Side D i j :=
      ⟨f,hf,sub (by simp),sub (by simp),fun g hg a b =>
        side _ hg (Finset.insert_subset a (Finset.singleton_subset_iff.mpr b))⟩
    obtain ⟨a,b⟩ := side_vertices pair
    have vi := old_ne fresh a
    have vj := old_ne fresh b
    have old : ({i,j}:Finset V) ∈ allEdges D := mem_edges.mpr ⟨by simp [ij],f,hf,sub⟩
    have clear (k : V) : ({v,k}:Finset V) ∉ allEdges D := by
      intro h
      obtain ⟨_,g,hg,s⟩ := mem_edges.mp h
      exact fresh (mem_vertices.mpr ⟨g,hg,s (by simp)⟩)
    have diff : ({v,i} : Finset V) ≠ {v,j} := by
      intro h
      have m := h ▸ (show i ∈ ({v,i}:Finset V) by simp)
      simp [vi,ij] at m
    have list : allEdges (glued D i j v) =
        insert {v,i} (insert {v,j} (allEdges D)) := by
      rw [glued,allEdges,Finset.biUnion_insert,tri_pairs vi vj ij]
      ext t
      rw [Finset.mem_union]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      unfold allEdges at old ⊢
      grind
    change (allEdges (glued D i j v)).card + 3 = 2 * (vertices (glued D i j v)).card
    rw [list,Finset.card_insert_of_notMem (by simp [clear,diff]),
      Finset.card_insert_of_notMem (clear j),membership pair,Finset.card_insert_of_notMem fresh]
    omega

theorem clique (h : Polygon D) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u : Edge D a b) (v : Edge D a c) (w : Edge D b c) : ({a,b,c} : Finset V) ∈ D := by
  induction h with
  | @start f hf =>
    obtain ⟨g,hg,ha,hb⟩ := u
    obtain ⟨k,hk,_,hc⟩ := v
    rw [Finset.mem_singleton.mp hg] at ha hb
    rw [Finset.mem_singleton.mp hk] at hc
    exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc)))
      (by simp [hf,ab,ac,bc]))
  | @ear D f e z _ hf he sub side fresh ih =>
    obtain ⟨i,j,ij,rfl⟩ := Finset.card_eq_two.mp he
    have pair : Side D i j :=
      ⟨f,hf,sub (by simp),sub (by simp),fun g hg x y =>
        side _ hg (Finset.insert_subset x (Finset.singleton_subset_iff.mpr y))⟩
    have done (x y : V) (hx : x ≠ z) (hy : y ≠ z) (xy : x ≠ y)
        (ex : Edge (glued D i j z) z x) (ey : Edge (glued D i j z) z y) :
        ({z,x,y}:Finset V) = {z,i,j} := by
      have p := new_end fresh ex hx
      have q := new_end fresh ey hy
      ext k
      simp only [Finset.mem_insert,Finset.mem_singleton]
      grind
    by_cases a' : a = z
    · subst z; exact Finset.mem_insert.mpr (Or.inl (done _ _ ab.symm ac.symm bc u v))
    by_cases b' : b = z
    · subst z
      rw [Finset.insert_comm a b]
      exact Finset.mem_insert.mpr (Or.inl (done _ _ ab bc.symm ac (edge_swap u) w))
    by_cases c' : c = z
    · subst z
      have eq : ({a,b,c}:Finset V) = {c,a,b} := by ext; simp only [Finset.mem_insert,Finset.mem_singleton];tauto
      rw [eq]
      exact Finset.mem_insert.mpr (Or.inl (done _ _ ac bc ab (edge_swap v) (edge_swap w)))
    obtain ⟨ha,hb⟩ := edge_vertices u
    have hc := (edge_vertices v).2
    change a ∈ vertices (glued D i j z) at ha
    change b ∈ vertices (glued D i j z) at hb
    change c ∈ vertices (glued D i j z) at hc
    rw [membership pair,Finset.mem_insert] at ha hb hc
    have a₁ := ha.resolve_left a'
    have b₁ := hb.resolve_left b'
    have c₁ := hc.resolve_left c'
    exact Finset.mem_insert_of_mem (ih (edge_old pair fresh a₁ b₁ u)
      (edge_old pair fresh a₁ c₁ v) (edge_old pair fresh b₁ c₁ w))

end Oct.Motion.Number
