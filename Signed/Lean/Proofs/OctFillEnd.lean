import OctFillSparse

/-! A leaf cut avoiding a designated root, and its unique active pair test.
The root may belong to the cut joint. -/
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


def EndCut (s : Finset Plane) (P : List Block) (v : Plane) :=
  ∃ l a z R, Divide s l a.sites z ∧ Branches l R ∧ v∈l ∧ P.Perm (R++[a])

theorem EndCut.attach {s l t : Finset Plane}  
    (d : Divide s l t z) (old : Branches l P) (root : x∈l) (tail : EndCut t Q z) :
    EndCut s (P++Q) x := by
  obtain ⟨m,a,w,R,e,f,both,reord⟩ := tail
  have sub : l ∩ m = {z} := by
    apply Subset.antisymm
    · rw [← d.joint];exact inter_subset_inter (Subset.refl _) e.lc
    exact singleton_subset_iff.mpr (mem_inter.mpr ⟨d.both.1,both⟩)
  have new : Divide (l∪m) l m z := ⟨rfl,sub,d.left,e.left⟩
  have cut : Divide s (l∪m) a.sites w := by
    refine ⟨by rw [union_assoc,e.cover,d.cover],?_,d.left.trans (card_le_card subset_union_left),e.right⟩
    ext y;rw [mem_inter,mem_union,mem_singleton]
    refine ⟨?_,by rintro rfl;exact ⟨.inr e.both.1,e.both.2⟩⟩
    rintro ⟨step,mk⟩
    have h : y∈m := by
      rcases step with ml|mm
      · have s' : y ∈ l∩t := mem_inter.mpr ⟨ml,e.rc mk⟩
        have meet : y=z := mem_singleton.mp (d.joint ▸ s')
        exact meet.symm ▸ both
      exact mm
    exact mem_singleton.mp (e.joint ▸ (show y∈m∩a.sites from mem_inter.mpr ⟨h,mk⟩))
  refine ⟨_,_,_,_,cut,.glue new old f,mem_union_left _ root,?_⟩
  rw [List.append_assoc];exact reord.append_left _

theorem choose_leaf (p : Branches s P) (root : x∈s) :
    (∃ b, P=[b] ∧ s=b.sites) ∨ EndCut s P x := by
  induction p generalizing x with
  | one a => exact .inl ⟨a,rfl,rfl⟩
  | @glue s l r z P Q d f g ih jh =>
    right
    rcases d.either root with h|h
    · rcases jh d.both.2 with ⟨a,rfl,rfl⟩|cut
      · exact ⟨_,_,_,_,d,f,h,List.Perm.refl _⟩
      exact EndCut.attach d f h cut
    have flip : EndCut s (Q++P) x := by
      rcases ih d.both.1 with ⟨a,rfl,rfl⟩|cut
      · exact ⟨_,_,_,_,d.flip,g,h,List.Perm.refl _⟩
      exact EndCut.attach d.flip g h cut
    obtain ⟨l,a,z,R,d',q,m,r⟩ := flip
    exact ⟨_,_,_,_,d',q,m,(List.perm_append_comm).trans r⟩

end Oct.Fill
#print axioms Oct.Fill.choose_leaf
