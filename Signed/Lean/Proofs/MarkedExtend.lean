import MarkedRetract

/-!
Extend the fan retraction by the identity elsewhere, before taking
the metric quotient. On a shared face both formulae select exactly
the same barycentric point of the retained space.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane} {q : V}

theorem away (x : Point D) (out : x.val ∉ realization (spokes D q)) :
    x.val ∈ realization (trim D q) := by
  apply trim_realize x.property
  obtain ⟨t,ht,m⟩ := x.property
  exact m.2.1 q (fun h => out ⟨t,mem_filter.mpr ⟨ht,h⟩,m⟩)

theorem Retracts.extend_fan {r} (h : Retracts (spokes D q) (trim (spokes D q) q) p r)
    (g : Solid D p) : ∃ R, Retracts D (trim D q) p R := by
  let F := spokes D q
  have sub : trim F q ⊆ trim D q := trim_mono _ (filter_subset _ _)
  have inc : Covers (trim D q) (trim F q) := fun _ m => ⟨_,sub m,Subset.refl _⟩
  let R (x : Point D) : Point (trim D q) :=
    if hx : x.val ∈ realization F then inc.up (r ⟨x.val,hx⟩) else ⟨x.val,away x hx⟩
  have fixed (x : Point D) (k : x.val ∈ realization (trim D q)) : (R x).val=x.val := by
    unfold R
    split
    · rename_i hx
      exact h.fixes ⟨x.val,hx⟩ (trim_realize hx (trim_zero k))
    · rfl
  refine ⟨R,fixed,?_⟩
  intro x y
  apply (g x y).short_map R
  intro i x y hx hy
  by_cases hit : q ∈ i.val
  · have m : i.val ∈ F := mem_filter.mpr ⟨i.property,hit⟩
    have kx : x.val ∈ realization F := ⟨_,m,hx⟩
    have ky : y.val ∈ realization F := ⟨_,m,hy⟩
    let X : Point F := ⟨x.val,kx⟩
    let Y : Point F := ⟨y.val,ky⟩
    have edge := Route.one (face:=panel F) (dev:=develop F p) (x:=X) (y:=Y) ⟨_,m⟩ hx hy
    have d := edge.bound
    rw [same_development (x:=X) (y:=x) p rfl,same_development (x:=Y) (y:=y) p rfl] at d
    obtain ⟨j,k⟩ := h.short X Y
    have w := inc.short (f:=id) j
    unfold R
    rw [dite_eq_left kx,dite_eq_left ky]
    exact ⟨w.1,w.2.trans (k.trans d)⟩
  · have m : i.val ∈ trim D q := by
      have e : i.val.erase q ∈ trim D q := mem_image_of_mem _ i.property
      rwa [erase_eq_of_notMem hit] at e
    have kx := fixed x ⟨_,m,hx⟩
    have ky := fixed y ⟨_,m,hy⟩
    have u : (R x).val ∈ simplex i.val := kx.symm ▸ (show x.val ∈ simplex i.val from hx)
    have v : (R y).val ∈ simplex i.val := ky.symm ▸ (show y.val ∈ simplex i.val from hy)
    have edge := Route.one (face:=panel (trim D q)) (dev:=develop _ p)
      (x:=R x) (y:=R y) ⟨_,m⟩ u v
    have d := edge.bound
    rw [same_development (x:=R x) (y:=x) p kx,same_development (x:=R y) (y:=y) p ky] at d
    exact ⟨edge.joined,d⟩

end Oct.Marked
