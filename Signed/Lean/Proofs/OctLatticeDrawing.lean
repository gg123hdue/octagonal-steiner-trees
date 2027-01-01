import OctLatticeReverse
import BridgeRoad

/-!
Unions of embedded rods and their incidences in the abstract polygon.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Wind hiding count
open Bridge.Rooted
namespace Developed

variable {V M J : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {U : Developed D p} {T : Topology M J} {lift : Node M J → Point D}
    {g : U.Lens}

structure Drawing (g : U.Lens) (T : Topology M J) (lift : Node M J → Point D) where
  polygon : Polygon D
  home : Option M ≃ Label D
  labels : ∀ i, lift (leaf i) = asPoint D (home i)
  arc : M ⊕ J → ℝ → Point D
  embedded : Bridge.Rooted.Embedded T lift arc
  start : ∀ e, arc e 0 = lift (T.parent e)
  stop : ∀ e, arc e 1 = lift (some e)
  roads : ∀ e, Line g (lift (T.parent e)) (lift (some e))
    (U.dev (lift (some e))-U.dev (lift (T.parent e))) (portion (arc e) 0 1)

namespace Drawing
variable (W : Drawing g T lift) {N K : List (Node M J)}
    {i j : Node M J} {x : Point D} {e : M ⊕ J}

def land (N : List (Node M J)) : Set (Point D) :=
  {z | (∃ i ∈ N, z = lift i) ∨
    ∃ e, T.parent e ∈ N ∧ some e ∈ N ∧ ∃ t ∈ Set.Ioo (0:ℝ) 1, z = W.arc e t}

theorem monotone (h : ∀ i ∈ N, i ∈ K) : W.land N ⊆ W.land K := by
  rintro z (⟨i,hi,e⟩|⟨f,u,v,g⟩)
  · exact .inl ⟨i,h i hi,e⟩
  exact .inr ⟨f,h _ u,h _ v,g⟩

theorem node (m : lift i ∈ W.land N) : i ∈ N := by
  rcases m with ⟨j,hj,e⟩|⟨f,_,_,t,h,e⟩
  · exact (W.embedded.nodes e).symm ▸ hj
  exact (W.embedded.free f t h _ e.symm).elim

include W in
theorem tip_free (j : J) : FreePoint (lift (joint j)) := by
  intro a e
  have eq : lift (joint j) = lift (leaf (W.home.symm a)) := by
    rw [W.labels,W.home.apply_symm_apply,e]
  have impossible := W.embedded.nodes eq
  cases e' : W.home.symm a <;> simp [joint,leaf,e'] at impossible

include W in
theorem across_ne (h : Across T e i j) : i ≠ j := by
  have ne := (W.roads e).path.ne
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> intro e' <;> exact ne (by rw [e'])

theorem intersection (h : ∀ w ∈ N, w ∈ K → w = i)
    (a : x ∈ W.land N) (b : x ∈ W.land K) : x = lift i := by
  rcases a with ⟨j,hj,rfl⟩|⟨e,u,v,t,ht,rfl⟩
  · rw [h j hj (W.node b)]
  rcases b with ⟨j,_,e'⟩|⟨f,u',v',s,hs,e'⟩
  · exact (W.embedded.free _ _ ht _ e').elim
  have same : e = f := by
    by_contra ne
    exact W.embedded.disjoint e f ne t s ht hs e'
  subst f
  have neq := W.across_ne (e:=e) (i:=T.parent e) (j:=some e) (.inr ⟨rfl,rfl⟩)
  exact (neq ((h _ u u').trans (h _ v v').symm)).elim

theorem portion_in (a : T.parent e ∈ N) (b : some e ∈ N) :
    portion (W.arc e) 0 1 ⊆ W.land N := by
  rintro _ ⟨t,⟨u,v⟩,rfl⟩
  rcases u.eq_or_lt with rfl|u
  · exact .inl ⟨_,a,W.start e⟩
  rcases v.eq_or_lt with rfl|v
  · exact .inl ⟨_,b,W.stop e⟩
  exact .inr ⟨_,a,b,t,⟨u,v⟩,rfl⟩

end Drawing
end Developed

end
end Oct.Lattice
