import OctLatticeSectorPattern

/-!
Two simultaneous interior contacts and a strictly positive deficit for arbitrary scale ratios.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

namespace Sector

open Bridge.Rooted
open Motion (Tree ray)

variable {M J L K : Type} [Fintype M] [Fintype J] [Fintype L] [Fintype K]
    {A : Tree M J} {D : Tree L K} {t : ℝ} {l : M ⊕ J → ℝ} {k : L ⊕ K → ℝ}

theorem two_models (g : Rigid A (A.nodePoint t l)) (h : Rigid D (D.nodePoint t k))
    (pos : ∀ e, 0 < l e) (alt : ∀ e, 0 < k e)
    (sign : A.sgn (A.outgoing none) = D.sgn (D.outgoing none))
    (colour : A.colour (A.outgoing none) ≠ D.colour (D.outgoing none)) :
    Pair (start A t) (start D t) (Sites A t l) (Sites D t k) := by
  have p := (rigid_pure g).1
  obtain ⟨F,m,w⟩ := frame p (A.unit (A.outgoing none))
  have a := canonical g pos m w
  rw [sign] at w
  have b := canonical h alt m w
  refine Pair.restore m (select a b ?_)
  obtain ⟨_,_,left,_⟩ := m.inverse
  intro eq
  have same := left.injective eq
  unfold start at same
  rw [sign] at same
  have k := congrArg (fun v : V => (D.sgn (D.outgoing none))⁻¹ • v) same
  have e : ray t (A.colour (A.outgoing none)) = ray t (D.colour (D.outgoing none)) := by
    simpa only [inv_smul_smul₀ (D.sgn_ne_zero _)] using k
  apply Motion.ray_transverse (Skeleton.inside p).1 (Skeleton.inside p).2 _ _ colour
  rw [e]
  unfold det
  ring

structure Contacts (a b x y : V) : Prop where
  left : N x = 1
  right : N y = 1
  first : Cone a b x
  second : Cone a b y
  values : N (x-y) = 0 ∨ N (x-y) = (1+q^2)/4 ∨ N (x-y) = u

theorem simultaneous (g : Rigid A (A.nodePoint t l)) (h : Rigid D (D.nodePoint t k))
    (pos : ∀ e, 0 < l e) (alt : ∀ e, 0 < k e)
    (sign : A.sgn (A.outgoing none) = D.sgn (D.outgoing none))
    (colour : A.colour (A.outgoing none) ≠ D.colour (D.outgoing none)) :
    ∃ (i : M) (j : L), Contacts (start A t) (start D t) (A.leaf t l i) (D.leaf t k j) := by
  obtain ⟨x,y,s,v,c,d,p,n,r⟩ := two_models g h pos alt sign colour
  obtain ⟨i,rfl⟩ := label s p
  obtain ⟨j,rfl⟩ := label v n
  exact ⟨i,j,p,n,c,d,r⟩

namespace Contacts
variable {a b x y : V} {s t : ℝ} (h : Contacts a b x y)
include h

theorem deficit (p : 0 < s) (m : 0 < t) :
    N (s • x - t • y) ≤ max s t - (1-u)*min s t :=
  margin h.left h.right (short h.values) p m

theorem gap (p : 0 < s) (m : 0 < t) : N (s • x - t • y) < max s t :=
  shorter h.left h.right (short h.values) p m

end Contacts

end Sector

end Assembly

end
end Oct.Lattice
