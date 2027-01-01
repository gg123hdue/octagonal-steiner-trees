import OctDirectTranslate
import OctAxes

/-! A direct frame for a secondary minimizer in the plane.
No convergence hypothesis on a family of smooth optimal drawings. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Arbor.Skeleton
open Oct.Lattice Oct.Direct Oct.Select Finset
open scoped Classical
variable {M J : Type} (t : Skeleton M J)
local notation "V" => (ℝ × ℝ)

def Linked (D : M ⊕ J → V) : Prop :=
  ∀ ⦃j k : J⦄ ⦃b : Bool⦄, t.child j b = .inr k →
    Set.range (t.fan D k) = Set.range (-t.fan D j)

theorem tri_injective {d : Fan} {f g h : V} (s : Tri (d 0) (d 1) (d 2) f g h) :
    Function.Injective d := by
  have sep {x y z f g h : V} (p : Tri x y z f g h) : x ≠ y := by
    rintro rfl
    have bad := p.distant
    norm_num at bad
  have a := sep s
  have b := sep s.rotate
  have c := sep s.rotate.rotate
  intro x y
  fin_cases x <;> fin_cases y <;> simp [a,b,c,a.symm,b.symm,c.symm]

variable {t} {u : M ⊕ J → V} {a : J}

theorem direct_align (h : t.Linked u) (e : t.out none=.inr a) (k : J) :
    Set.range (t.fan u k) = Set.range (signed (!(t.inks (.inr k))) ∘ t.fan u a) := by
  suffices ∀ z : M ⊕ J, ∀ i : J, z=.inr i →
      Set.range (t.fan u i) = Set.range (signed (!(t.inks z)) ∘ t.fan u a) from
    this _ k rfl
  intro z
  induction z using t.node_induction with
  | base =>
    rintro i hi
    have eq := Sum.inr.inj (hi.symm.trans e)
    subst i
    rw [first_ink]
    rfl
  | next j b ih =>
    intro i hi
    rw [h hi,next_ink]
    change Set.range (Neg.neg ∘ t.fan u j) = _
    rw [Set.range_comp,ih j rfl,← Set.range_comp]
    exact neg_range _ _

theorem direct_describe (h : t.Linked u) (e : t.out none=.inr a) (i : M ⊕ J) :
    ∃ k, u i = signed (t.inks i) (t.fan u a k) := by
  obtain ⟨_|⟨j,b⟩,rfl⟩ := t.out.surjective i
  · refine ⟨0,?_⟩
    rw [t.first_ink,e]
    exact (neg_neg _).symm
  · have p : u (t.child j b) ∈ Set.range (t.fan u j) := by
      cases b
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    rw [direct_align h e] at p
    obtain ⟨k,hk⟩ := p
    refine ⟨k,?_⟩
    rw [t.next_ink]
    exact hk.symm

theorem direct_paint (h : t.Linked u) (inj : ∀ j, Function.Injective (t.fan u j)) (e : t.out none=.inr a) :
    ∃ c, t.proper c ∧ ∀ i, u i = signed (t.inks i) (t.fan u a (c i)) := by
  choose c hc using direct_describe h e
  refine ⟨c,⟨?_,?_⟩,hc⟩
  · intro j b he
    have p : -u (.inr j) = u (t.child j b) := by
      rw [hc (.inr j),hc (t.child j b),next_ink,signed_flip,he]
    cases b
    · exact absurd (inj j (a₁:=0) (a₂:=1) p) (by decide)
    · exact absurd (inj j (a₁:=0) (a₂:=2) p) (by decide)
  · intro j he
    have p : u (t.child j true) = u (t.child j false) := by
      rw [hc (t.child j true),hc (t.child j false),next_ink,next_ink,he]
    exact absurd (inj j (a₁:=2) (a₂:=1) p) (by decide)

variable (t) [Fintype M] [Fintype J] {z D : M ⊕ J → V} {l : M ⊕ J → ℝ}

theorem linked_of_comparisons {f : M ⊕ J → V}
    (force : ∀ j, Tri (-D (.inr j)) (D (t.child j false)) (D (t.child j true))
        (-f (.inr j)) (f (t.child j false)) (f (t.child j true)))
    (ray : ∀ e, z e = l e • D e) (positive : ∀ e, 0 < l e)
    (secondary : t.LeastChords z) : t.Linked D := by
  intro j k b e
  have L : Tri (D (t.child j b)) (-D (.inr j)) (D (t.child j (!b)))
      (f (t.child j b)) (-f (.inr j)) (f (t.child j (!b))) := by
    cases b
    · exact (force j).rotate.flip
    · exact (force j).rotate.rotate
  rw [e] at L
  have alt := sync L (force k) (positive (.inr j)) (positive (t.child j (!b)))
    (positive (t.child k false)) (positive (t.child k true)) (fun w => by
      have hm := t.compare_pair e secondary w
      simp only [ray,smul_neg] at hm ⊢
      exact hm)
  rw [Select.range_eq,Select.range_eq]
  ext x
  cases b <;> rcases alt with ⟨i,r⟩|⟨i,r⟩ <;>
    simp [fan,Bool.not_true,Bool.not_false] at i r ⊢ <;>
    simp only [i,r,e] <;> tauto

/-- A secondary minimum on a positive trivalent topology in the plane
admits one signed octagonal frame and a proper colouring. -/
theorem direct_uniform (root : t.out none=.inr a)
    (minim : ∀ m, mass z ≤ mass (z + t.motions m))
    (secondary : t.LeastChords z)
    (ray : ∀ e, z e = l e • D e) (positive : ∀ e, 0 < l e)
    (unit : ∀ e, N (D e) = 1) :
    InFrame (t.fan D a 0) (t.fan D a 1) (t.fan D a 2) ∧
    ∃ c, t.proper c ∧ ∀ i, D i = signed (t.inks i) (t.fan D a (c i)) := by
  obtain ⟨f,_,H⟩ := t.tree_forces minim ray positive unit
  have d := t.linked_of_comparisons H ray positive secondary
  have inj : ∀ j, Function.Injective (t.fan D j) := fun j => tri_injective (H j)
  exact ⟨(H a).frame,direct_paint d inj root⟩

end Oct.Arbor.Skeleton

#print axioms Oct.Arbor.Skeleton.direct_uniform
