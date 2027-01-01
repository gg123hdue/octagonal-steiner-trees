import OctGermPatch

/-! At a marked collision, the bottleneck between selected contacts
would be strictly smaller than the cut identity permits. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Oct.Lattice.Assembly.Sector
open Marked Motion Motion.Spoke
open Bridge.Rooted
open Extremal (dev)
open FixedType.Barrier
open Smooth (G)
open scoped Classical

variable {M J Z : Type} [DecidableEq Z] [Fintype Z] [Fintype M] [Fintype J]
    {T : Motion.Tree M J} {τ : Colour ≃ Colour}
    {e : M ⊕ J} {j : J} {x : Node M J} {m : Option M}
    {u v w : Limb M J} {A : Motion.Mesh Z} {a : Option M ↪ Z}
    {p : Z → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}
    {P Q : Part A M}

theorem reject (h : Frozen T A a p t l g) (d : separated A p g)
    (s : SplitAt T τ A a p t l g m e j u v w P Q) (f : BlockInfo s.first)
    (k : BlockInfo s.second) (b : SectorPatch T A p t l g j u v) : False := by
  obtain ⟨i,q,c,dx,dy,eq⟩ := apex_pair h d s f k
  obtain ⟨H,hx,hy⟩ := separator _ _ c.area
  have xi := in_cone c.first hx hy
  have yi := in_cone c.second hx hy
  obtain ⟨sx,_,walkx⟩ := along_block h d s.first f i dx hx xi
  obtain ⟨sy,walky,_⟩ := along_block h d s.second k q dy hy yi
  have path := walkx.trans ((patch h s b hx hy).trans walky)
  have gate : Germ.Barrier A.faces p := Germ.weak_gate (T:=A)
    (fun hp => Motion.Spoke.positive_blocked hp) h.valid
  have gap : N (p (a (P.name i)) - p (a (Q.name q))) <
      max (N (p (a (P.name i)) - p (a m))) (N (p (a (Q.name q)) - p (a m))) := by
    rw [c.left,c.right]
    exact c.gap
  have bad := gate _ _ _ H dx dy gap sx sy xi yi path
  rw [eq] at bad
  change max (scale P) (scale Q) <
      max (N (p (a (P.name i)) - p (a m))) (N (p (a (Q.name q)) - p (a m))) at bad
  rw [c.left,c.right] at bad
  exact lt_irrefl _ bad

end Oct.Lattice.Assembly.Sector
