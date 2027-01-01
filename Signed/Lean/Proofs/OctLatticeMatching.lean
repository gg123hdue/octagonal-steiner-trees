import OctLatticeSkeleton

/-!
Every unit model identifies the original named abstract tree with the same ten-vertex skeleton.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

open Bridge.Rooted
namespace Skeleton
variable {M J : Type} [Fintype M] [Fintype J] {A : Topology M J}
    {w : Node M J → ℝ × ℝ}

def joints (A : Topology M J) :=
  (univ : Finset (M ⊕ J)).toList.map (fun e => (A.parent e,some e))

def names (M J : Type) [Fintype M] :=
  (univ : Finset (Option M)).toList.map (fun i => (leaf i : Node M J))

def Border (x : Node M J) := x ∈ names M J
def Next (A : Topology M J) (x y : Node M J) := (x,y) ∈ joints A ∨ (y,x) ∈ joints A

def Centre (A : Topology M J) (x : Node M J) :=
  ¬ Border x ∧ ∃ y z, y ≠ z ∧ ¬ Border y ∧ ¬ Border z ∧ Next A x y ∧ Next A x z

def joined {X : Type} (f : X → ℝ × ℝ) (E : List (X × X)) :=
  (E.map (fun e => (f e.1,f e.2))).map Bridge.segment

theorem along {X : Type} (f : X → ℝ × ℝ) (E : List (X × X)) (x y : ℝ × ℝ) :
    Bridge.segment (x,y) ∈ joined f E ↔
      ∃ i j, ((i,j) ∈ E ∨ (j,i) ∈ E) ∧ f i = x ∧ f j = y := by
  rw [joined,List.map_map]
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,k,e⟩ := List.mem_map.mp h
    rcases (Bridge.segment_iff (f i,f j) (x,y)).mp e with a|b
    · exact ⟨i,j,.inl k,Prod.mk.inj a⟩
    exact ⟨j,i,.inr k,(Prod.mk.inj b).2,(Prod.mk.inj b).1⟩

  rintro ⟨i,j,h,rfl,rfl⟩
  rcases h with l|r
  · exact List.mem_map.mpr ⟨_,l,rfl⟩
  exact List.mem_map.mpr ⟨_,r,(Bridge.segment_iff (f j,f i) (f i,f j)).mpr (.inr rfl)⟩

abbrev At (i : Id) := (site i).pt

theorem at_inj : Function.Injective At :=
  fun _ _ e => unique (congrArg Prod.snd e)

theorem read_joined {X : Type} {f : X → ℝ × ℝ} (inj : Function.Injective f)
    (E : List (X × X)) (i j : X) :
    Bridge.segment (f i,f j) ∈ joined f E ↔ (i,j) ∈ E ∨ (j,i) ∈ E := by
  rw [along]
  constructor
  · rintro ⟨u,v,h,g,k⟩
    rwa [← inj g,← inj k]
  intro h
  exact ⟨i,j,h,rfl,rfl⟩

theorem read_names {X : Type} {f : X → ℝ × ℝ} (inj : Function.Injective f)
    (E : List X) (i : X) : f i ∈ E.map f ↔ i ∈ E := by
  constructor
  · intro h
    obtain ⟨u,k,h⟩ := List.mem_map.mp h
    rwa [← inj h]
  exact List.mem_map_of_mem

structure Match (A : Topology M J) (w : Node M J → ℝ × ℝ) where
  index : Node M J ≃ Id
  point : ∀ x, At (index x) = w x
  tip : ∀ x, Tip (index x) ↔ Border x
  edge : ∀ x y, Adj (index x) (index y) ↔ Next A x y

theorem labeling (h : Bridge.RealGeometry.Same (native A w) Bridge.RealGeometry.six) :
    Nonempty (Match A w) := by
  have rods : (joined w (joints A)).Perm (joined At bars) := by
    have g := h.rods
    rw [drawn] at g
    simpa only [joined,joints,native,Motion.Tree.net,List.map_map,Function.comp_def] using g
  have marks : ((names M J).map w).Perm (ends.map At) := by
    have g := h.marks
    rw [listed] at g
    simpa only [names,native,List.map_map,Function.comp_def] using g
  have exist (i : Id) : ∃ x : Node M J, w x = At i := by
    obtain ⟨j,adj⟩ := incident i
    have z := rods.mem_iff.mpr ((read_joined at_inj bars i j).mpr adj)
    obtain ⟨x,_,_,eq,_⟩ := (along _ _ _ _).mp z
    exact ⟨x,eq⟩
  choose a eq using exist
  have size : Fintype.card (M ⊕ J) = 9 := by
    have m := rods.length_eq
    simpa [joined,joints,bars] using m
  have bij : Function.Bijective a := by
    apply (Fintype.bijective_iff_injective_and_card a).mpr
    refine ⟨fun i j e => at_inj (by rw [← eq i,← eq j,e]),?_⟩
    rw [show Fintype.card Id = 10 from Fintype.card_fin _,Fintype.card_option,size]
  let f := (Equiv.ofBijective a bij).symm
  have points (x) : At (f x) = w x := by
    rw [← eq]
    exact congrArg w (f.symm_apply_apply x)
  have inj : Function.Injective w := fun i j h => f.injective (at_inj (by rw [points,points,h]))

  refine ⟨f,points,?_,?_⟩
  · intro x
    unfold Tip Border
    rw [← read_names at_inj,points,← marks.mem_iff,read_names inj]
  intro x y
  unfold Adj Next
  rw [← read_joined at_inj,points,points,← rods.mem_iff,read_joined inj]

theorem Match.centre (g : Match A w) (x : Node M J) : Middle (g.index x) ↔ Centre A x := by
  rw [core,g.tip]
  constructor
  · rintro ⟨u,i,j,n,s,t,e,d⟩
    obtain ⟨a,rfl⟩ := g.index.surjective i
    obtain ⟨b,rfl⟩ := g.index.surjective j
    exact ⟨u,a,b,fun h => n (congrArg _ h),mt (g.tip _).mpr s,
      mt (g.tip _).mpr t,(g.edge _ _).mp e,(g.edge _ _).mp d⟩
  rintro ⟨u,i,j,n,s,t,e,d⟩
  exact ⟨u,_,_,g.index.injective.ne n,mt (g.tip _).mp s,
    mt (g.tip _).mp t,(g.edge _ _).mpr e,(g.edge _ _).mpr d⟩

end Skeleton

end Assembly

end
end Oct.Lattice
