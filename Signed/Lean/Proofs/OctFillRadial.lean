import OctFillEnd

/-! A nonlocal contact joins two marks which do not lie in a single block.
The criterion is independent of the supplied ordering. -/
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


def Remote (s : Finset Plane) (P : List Block) (x y : Plane) :=
  x∈s ∧ y∈s ∧ level s x y=dist x y ∧ ∀ a∈P, x∈a.sites → y∉a.sites

def Radial (s : Finset Plane) (P : List Block) (x : Plane) :=
  ∀ a∈P, ∃ y, ∀ v w, Remote s P v w → w∈a.sites → w≠x → v=x ∧ w=y

theorem Approx.reorder {m : ℕ} (h : Approx s P m) (perm : P.Perm Q) : Approx s Q m := by
  have eq : ink P=ink Q := by
    ext x
    rw [NearBlocks.ink_cloud,NearBlocks.ink_cloud]
    simp only [NearBlocks.Cloud,perm.mem_iff]
  unfold Approx at h ⊢
  rw [← eq];exact h

theorem radial_padding {m : ℕ} (p : Layout s A P) (base : x∈s)
    (few : Radial s P x) (slots : P.length≤m) : Approx s P m := by
  rcases choose_leaf p.tree base with ⟨b,e,f⟩|⟨l,a,z,R,d,tree,root,perm⟩
  · exact approx_of_fill (fillable p slots (.inl (f.symm ▸ block_outlet b)))
  have paths := p.incidence.paths.exchange perm
  have single := Branches.one a
  obtain ⟨K,q⟩ := tree.accept (d.routes tree.cover single.cover paths)
  have check (u : Plane) (hu : u∈l) (w : Plane) (hw : w∈a.sites) :
      max (K u z) (a.threshold z w) ≤ dist u w := by
    rw [← q.tracks _ hu _ d.both.1,← a.level_eq _ d.both.2 _ hw]
    exact d.bridge tree.cover single.cover paths _ hu _ hw
  apply Approx.reorder _ perm.symm
  have mema := perm.mem_iff.mpr (show a∈R++[a] from by simp)
  obtain ⟨y,only⟩ := few a mema
  apply sparse_leaf q d check _ (perm.length_eq.symm.trans_le slots)
  refine ⟨x,y,?_⟩
  intro v hv vn w hw wn fee
  have out : w∉l := by
    intro ml
    have joint := mem_inter.mpr (show w∈l ∧ w∈a.sites from ⟨ml,hw⟩)
    rw [d.joint] at joint
    exact wn (mem_singleton.mp joint)
  have bad : v∉a.sites := by
    intro mv
    have joint := mem_inter.mpr (show v∈l ∧ v∈a.sites from ⟨hv,mv⟩)
    rw [d.joint] at joint
    exact vn (mem_singleton.mp joint)
  have remote : Remote s P v w := by
    refine ⟨d.lc hv,d.rc hw,?_,?_⟩
    · have j := Layout.join d q (.one a) check
      rw [j.tracks _ (d.lc hv) _ (d.rc hw)]
      change Assembly.fuse l z K a.threshold v w = _
      rw [Assembly.fuse,ite_eq_left hv,ite_eq_right out,Block.threshold,ite_eq_right wn.symm]
      exact fee
    intro c hc cut
    rcases List.mem_append.mp (perm.mem_iff.mp hc) with pre|right
    · exact fun hit => out (tree.cover.member pre hit)
    exact (bad ((List.mem_singleton.mp right) ▸ cut)).elim
  exact only _ _ remote hw (fun e => out (e.symm ▸ root))

theorem one_extra {m : ℕ} (p : Layout s A P) (slots : P.length ≤ m)
    (test : ∃ x y, ∀ v w, Remote s P v w → (v=x ∧ w=y) ∨ (v=y ∧ w=x)) :
    Approx s P m := by
  obtain ⟨x,y,single⟩ := test
  by_cases live : x ∈ s
  · apply radial_padding p live _ slots
    intro a _
    refine ⟨y,?_⟩
    intro v w rw' _ ne
    exact (single _ _ rw').resolve_right (fun k => ne k.2)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<s.card by have := Images.two p;omega)
  apply radial_padding p hz _ slots
  intro a _
  refine ⟨z,?_⟩
  intro v w rw' _ _
  rcases single _ _ rw' with ⟨rfl,_⟩|⟨_,rfl⟩
  · exact (live rw'.1).elim
  exact (live rw'.2.1).elim

end Oct.Fill
#print axioms Oct.Fill.radial_padding
#print axioms Oct.Fill.one_extra
