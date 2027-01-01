import OctFillHub

/-! A test on a single peripheral block, in the undirected graph of tight
pairs. Either a local hub or a free end is enough for any budget. -/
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


def ExternalHub (s : Finset Plane) (P : List Block) (a : Block) (z : Plane) :=
  ∃ y, ∀ v w, Remote s P v w → w∈a.sites → w≠z → v∉a.sites → v=y

theorem peripheral {m : ℕ} (p : Layout s A P) (d : Divide s t a.sites z)
    (tree : Branches t Q) (perm : P.Perm (Q++[a]))
    (few : ExternalHub s P a z) (slots : P.length≤m) : Approx s P m := by
  obtain ⟨y,hub⟩ := few
  have paths := p.incidence.paths.exchange perm
  have single := Branches.one a
  obtain ⟨K,q⟩ := tree.accept (d.routes tree.cover single.cover paths)
  have check (u : Plane) (hu : u∈t) (w : Plane) (hw : w∈a.sites) :
      max (K u z) (a.threshold z w) ≤ dist u w := by
    rw [← q.tracks _ hu _ d.both.1,← a.level_eq _ d.both.2 _ hw]
    exact d.bridge tree.cover single.cover paths _ hu _ hw
  apply Approx.reorder _ perm.symm
  apply hub_cut q d check (y:=y) _ (perm.length_eq.symm.trans_le slots)
  intro v hv vn w hw wn fee
  have out : w∉t := by
    intro ml
    have joint := mem_inter.mpr (show w∈t ∧ w∈a.sites from ⟨ml,hw⟩)
    rw [d.joint] at joint
    exact wn (mem_singleton.mp joint)
  have bad : v∉a.sites := by
    intro mv
    have joint := mem_inter.mpr (show v∈t ∧ v∈a.sites from ⟨hv,mv⟩)
    rw [d.joint] at joint
    exact vn (mem_singleton.mp joint)
  have remote : Remote s P v w := by
    refine ⟨d.lc hv,d.rc hw,?_,?_⟩
    · have j := Layout.join d q (.one a) check
      rw [j.tracks _ (d.lc hv) _ (d.rc hw)]
      change Assembly.fuse t z K a.threshold v w = _
      rw [Assembly.fuse,ite_eq_left hv,ite_eq_right out,Block.threshold,ite_eq_right wn.symm]
      exact fee
    intro c hc cut
    rcases List.mem_append.mp (perm.mem_iff.mp hc) with pre|right
    · exact fun hit => out (tree.cover.member pre hit)
    exact (bad ((List.mem_singleton.mp right) ▸ cut)).elim
  exact hub _ _ remote hw wn bad



def LeafMark (s : Finset Plane) (P : List Block) (a : Block) (z : Plane) :=
  ∃ t Q, Divide s t a.sites z ∧ Branches t Q ∧ P.Perm (Q++[a])

theorem obstruction_graph {m : ℕ} (p : Layout s A P) (slots : P.length≤m)
    (jammed : ¬ Approx s P m) (root : x∈s) :
    ∃ a z, LeafMark s P a z ∧ (x∈a.sites → x=z) ∧
      ∃ v w v' w', Remote s P v w ∧ Remote s P v' w' ∧ w∈a.sites ∧ w'∈a.sites ∧
        w≠z ∧ w'≠z ∧ v∉a.sites ∧ v'∉a.sites ∧ v≠v' := by
  rcases choose_leaf p.tree root with ⟨b,e,f⟩|⟨l,a,z,R,d,tree,old,perm⟩
  · exact (jammed (approx_of_fill (fillable p slots (.inl (f.symm ▸ block_outlet b))))).elim
  refine ⟨a,z,⟨_,_,d,tree,perm⟩,?_,?_⟩
  · intro m
    have joint : x∈l∩a.sites := mem_inter.mpr ⟨old,m⟩
    rw [d.joint] at joint;exact mem_singleton.mp joint
  have blocked : ¬ExternalHub s P a z := fun set' => jammed (peripheral p d tree perm set' slots)
  unfold ExternalHub at blocked
  push Not at blocked
  obtain ⟨v,w,one,mw,nw,off,_⟩ := blocked z
  obtain ⟨v',w',two,mw',nw',off',ne⟩ := blocked v
  exact ⟨_,_,_,_,one,two,mw,mw',nw,nw',off,off',ne.symm⟩

/-- The test applies to unrelated layouts and different numbers of old
blocks. It permits disjoint clusters of tight pairs. -/
def Amenable (s : Finset Plane) (P : List Block) :=
  Outlet s ∨ (∃ a z, LeafMark s P a z ∧ ExternalHub s P a z)

theorem can_pad {m : ℕ} (p : Layout s A P) (slots : P.length ≤ m)
    (h : Amenable s P ∨ P.length=m) : Approx s P m := by
  rcases h with (out|⟨a,z,⟨_,_,d,w,e⟩,hub⟩)|exact'
  · exact approx_of_fill (fillable p slots (.inl out))
  · exact peripheral p d w e hub slots
  exact approx_of_fill (fillable p slots (.inr exact'))

theorem fixed_to_amenable {m : ℕ} {K : ℝ} (nn : 0≤K) (valid : Fixed m K) (p : Layout s A P)
    (q : Layout t B Q) (slots : P.length ≤ m) (slots' : Q.length ≤ m)
    (hs : Amenable s P ∨ P.length=m) (ht : Amenable t Q ∨ Q.length=m) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
    K * Metric.hausdorffDist (ink P) (ink Q) :=
  transfer_approx nn valid p q (can_pad p slots hs) (can_pad q slots' ht)

end Oct.Fill
#print axioms Oct.Fill.obstruction_graph
#print axioms Oct.Fill.fixed_to_amenable
