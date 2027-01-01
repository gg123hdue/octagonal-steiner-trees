import OctLatticeNine
import OctLatticeFixed

/-!
All developed unit contacts lie on triangulation edges and lift at their exact distance, including after linear maximization.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

open Motion (Tree Mesh XY)
open Motion.Tilt (base)
open Bridge.Rooted
open FixedType
open Extremal (dev)

variable {M J : Type} [Fintype M] [DecidableEq M] [Fintype J]
    {A : Tree M J} {U : Mesh (Space M 0)} {q : Space M 0 → XY}

theorem unit_positions (g : Perfect A U (marks M 0) q) (size : Fintype.card M = 5) :
    ∃ f : Space M 0 → Plane, univ.image f = Six.terminals ∧
      ∀ i j, dist (f i) (f j) = dist (dev (factor M • q) i) (dev (factor M • q) j) := by
  obtain ⟨s,l,Y,pure,d⟩ := g.2.2.2.2
  obtain ⟨⟨a,F,m,w⟩,_⟩ := installed g size pure d
  let f := fun i => Plane.mk (a + F (factor M • q i))
  have all : (univ : Finset (Option M)).image (marks M 0) = univ := by
    exact image_univ_of_surjective (by
      rintro (i|k)
      · exact ⟨i,rfl⟩
      exact Fin.elim0 k)
  have atMark (i : Option M) : f (marks M 0 i) =
      ⟨a + F (A.nodePoint s (factor M • l) (leaf i))⟩ := by
    simp only [f,fixed_mark d.toFixed,scaled_node]
  refine ⟨f,?_,?_⟩
  · have p := w.marks.map Plane.mk
    rw [← all,image_image,Six.terminals,Six.marks_id]
    ext x
    rw [List.mem_toFinset,← p.mem_iff]
    simp [native,List.map_map,Function.comp_def,atMark]
  intro i j
  change N ((a + F (factor M • q i)) - (a + F (factor M • q j))) =
    N ((factor M • q i) - (factor M • q j))
  rw [add_sub_add_left_eq_sub,← m.sub,m.norm]

theorem unit_contact (g : Perfect A U (marks M 0) q) (size : Fintype.card M = 5)
    (i j : Space M 0) (touch : N ((factor M • q) i - (factor M • q) j) = 1) :
    Side U.faces i j := by
  obtain ⟨_,onto,isom⟩ := unit_positions g size
  have card : Fintype.card (Space M 0) = 6 := by
    simp [Space,Motion.Labels,Fintype.card_sum,Fintype.card_option,size]
  exact Contact.side U.polygon U.full g.2.1 card onto isom i j touch

theorem same_panel {V : Type} [DecidableEq V] (T : Mesh V) (p : V → XY)
    (i j : V) (side : Side T.faces i j) :
    base T p i j = N (p i - p j) := by
  obtain ⟨_,r,hr,hi,hj⟩ := side
  let f : Face T.faces := ⟨r,hr⟩
  have x : T.atLabel i ∈ panel T.faces f := dirac_mem hi
  have y : T.atLabel j ∈ panel T.faces f := dirac_mem hj
  rw [base,T.oct_panel p x y,T.at_coords,T.at_coords]

theorem unit_intrinsic (g : Perfect A U (marks M 0) q) (size : Fintype.card M = 5)
    (i j : Space M 0) (touch : N (q i - q j) = (factor M)⁻¹) :
    base U q i j = (factor M)⁻¹ := by
  have h := factor_pos (M:=M) (by omega)
  have t : N ((factor M • q) i - (factor M • q) j) = 1 := by
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,N_smul,abs_of_pos h,touch,mul_inv_cancel₀ h.ne']
  exact (same_panel U q i j (unit_contact g size i j t)).trans touch

open Arbor (anchors)
open Extremal (plain)
variable {V : Type} [DecidableEq V] [Fintype V]
    {T : Mesh V} {a : Option M ↪ V} {p : V → XY} {s : ℝ}
    {l : M ⊕ J → ℝ} {Y : Node M J → T.Pt}

theorem fixed_intrinsic (tidy : Tidy A) (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5)
    (f : Frozen A T a p s l Y) (h : 1 ≤ alpha * plain T.faces (anchors T a) p)
    (i j : Option M) (support : (FixedType.Gauge.intrinsic i j).Supports A)
    (touch : N (p (a i) - p (a j)) = (factor M)⁻¹) :
    base T p (a i) (a j) = (factor M)⁻¹ := by
  obtain ⟨U,q,g,ge⟩ := improve tidy support many small f h
  have m := coordinate tidy many small f h g
  have k (i) : p (a i) = q (marks M 0 i) := congrFun m i
  have low : N (p (a i) - p (a j)) ≤ base T p (a i) (a j) := by
    have e := (T.polygon.joined (Motion.Mesh.placement p)
      (T.atLabel (a i)) (T.atLabel (a j))).chord
    change N (T.coords p _ - T.coords p _) ≤ _ at e
    rwa [T.at_coords,T.at_coords] at e
  rw [touch] at low
  rw [k i,k j] at touch
  exact le_antisymm (ge.trans_eq (unit_intrinsic g (FixedType.six f h small) _ _ touch)) low

end Assembly

end
end Oct.Lattice
