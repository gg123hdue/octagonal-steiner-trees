import OctFillDegree

/-! Counting all leaf cuts, including the cuts away from the chosen root.
Each unordered nonlocal contact is charged at most twice. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Fill
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.GridProof Oct.Proximity Oct.Model Oct.Switch

variable {F : V → V} {C U : Finset Grid} {i j : Grid}


def Edges (s : Finset Plane) (P : List Block) : Finset (Plane×Plane) :=
  (s ×ˢ s).filter (fun e => Remote s P e.1 e.2)

theorem remote_pair {e : Plane×Plane} : e ∈ Edges s P ↔ Remote s P e.1 e.2 := by
  rw [Edges,mem_filter];exact ⟨And.right,fun h => ⟨mem_product.mpr ⟨h.1,h.2.1⟩,h⟩⟩

theorem Remote.rev (h : Remote s P x y) : Remote s P y x := by
  exact ⟨h.2.1,h.1,by rw [(ultra _).symm,dist_comm,h.2.2.1],
    fun b hb hy hx => h.2.2.2 _ hb hx hy⟩

theorem LeafMark.terminal (leaf : LeafMark s P a z) (mark : y∈a.sites) (miss : y≠z)
    (other : b∈P) (held : y∈b.sites) : b=a := by
  obtain ⟨l,T,d,t,perm⟩ := leaf
  rcases List.mem_append.mp (perm.mem_iff.mp other) with earlier|late
  · have old : y ∈ l∩a.sites := mem_inter.mpr ⟨t.cover.member earlier held,mark⟩
    rw [d.joint] at old
    exact False.elim (miss (mem_singleton.mp old))
  exact List.mem_singleton.mp late

def distal (s : Finset Plane) (P : List Block) (a : Block) :=
  (Edges s P).filter (fun e => e.2∈a.sites ∧ e.1∉a.sites ∧
    ∃ z, LeafMark s P a z ∧ e.2≠z)

theorem leaf_crossings {m : ℕ} (p : Layout s A P) (slots : P.length≤m) (jammed : ¬Approx s P m)
    (leaf : LeafMark s P a z) : 2 ≤ (distal s P a).card := by
  obtain ⟨l,R,d,f,g⟩ := leaf
  have deny : ¬ExternalHub s P a z := fun ok => jammed (peripheral p d f g ok slots)
  unfold ExternalHub at deny
  push Not at deny
  obtain ⟨v,w,x,hw,wn,off,_⟩ := deny z
  obtain ⟨u,j,y,hj,jn,out,ne⟩ := deny v
  have leaf' : LeafMark s P a z := ⟨_,_,d,f,g⟩
  have e : (v,w) ∈ distal s P a :=
    mem_filter.mpr ⟨remote_pair.mpr x,hw,off,z,leaf',wn⟩
  have r : (u,j) ∈ distal s P a :=
    mem_filter.mpr ⟨remote_pair.mpr y,hj,out,z,leaf',jn⟩
  exact one_lt_card.mpr ⟨_,e,_,r,fun eq => ne (congrArg Prod.fst eq.symm)⟩

theorem leaf_count {m : ℕ} (p : Layout s A P) (slots : P.length≤m) (jammed : ¬Approx s P m)
    (H : Finset Block) (leaves : ∀ a∈H, ∃ z, LeafMark s P a z) :
    2*H.card ≤ (Edges s P).card := by
  have apart : (↑H : Set Block).PairwiseDisjoint (distal s P) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro e here there
    obtain ⟨_,mi,_,z,cut,clean⟩ := mem_filter.mp here
    obtain ⟨_,mi',_,_,⟨_,_,_,_,perm⟩,_⟩ := mem_filter.mp there
    have bMem := perm.mem_iff.mpr (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    exact ne (cut.terminal mi clean bMem mi').symm
  have dry (a : Block) (ha : a∈H) : 2≤(distal s P a).card := by
    obtain ⟨_,k⟩ := leaves _ ha
    exact leaf_crossings p slots jammed k
  calc
    _ = ∑ _a∈H, (2:ℕ) := by simp [mul_comm]
    _ ≤ ∑ a∈H, (distal s P a).card := sum_le_sum dry
    _ = (H.biUnion (distal s P)).card := (card_biUnion apart).symm
    _ ≤ (Edges s P).card := card_le_card (by intro e he;obtain ⟨a,_,m⟩ := mem_biUnion.mp he;exact (mem_filter.mp m).1)

theorem leaf_majority {m : ℕ} (p : Layout s A P) (slots : P.length≤m)
    (H : Finset Block) (leaves : ∀ a∈H, ∃ z, LeafMark s P a z)
    (more : (Edges s P).card < 2*H.card) : Approx s P m := by
  by_contra late
  exact more.not_ge (leaf_count p slots late H leaves)

end Oct.Fill
#print axioms Oct.Fill.leaf_majority
