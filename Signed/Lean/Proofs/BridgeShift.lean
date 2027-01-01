import BridgeSelectArms
/-! At a trivalent neighbour the three selected colours exhaust every positive arm, even after zero contractions. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked
open Oct.Extremal (dev cost plain)
open scoped Classical
open Filter _root_.Topology
open Oct.Motion (Mesh)


variable {M J W : Type} [DecidableEq W] {T : Topology M J}
variable {A : Motion.Mesh W} {p : W → Site} {home : Option M ↪ Label A.faces}
variable {lift : Node M J → A.Pt} {O : Site} {t : ℝ} {len : M ⊕ J → ℝ}
variable {x y z : A.Pt} {u : ℝ → A.Pt} {a b : ℝ} {e f : M ⊕ J}

namespace Limit
open Collapse

private theorem three_codes {D : Set Code} {i j k : Code}
    (kind : Triad D) (a : i ∈ D) (b : j ∈ D) (c : k ∈ D)
    (nj : j ≠ i) (nk : k ≠ i) (jk : k ≠ j) (v : Code) (hv : v ∈ D) :
    v=i ∨ v=j ∨ v=k := by
  obtain ⟨s,h⟩ := kind
  have xi := (h i).mp a
  have xj := (h j).mp b
  have xk := (h k).mp c
  have xv := (h v).mp hv
  have ij : j.2 ≠ i.2 := fun e => nj (Prod.ext (xj.trans xi.symm) e)
  have ki : k.2 ≠ i.2 := fun e => nk (Prod.ext (xk.trans xi.symm) e)
  have kj : k.2 ≠ j.2 := fun e => jk (Prod.ext (xk.trans xj.symm) e)
  have tr : ∀ (x y z w : Fin 3), y ≠ x → z ≠ x → z ≠ y →
      w=x ∨ w=y ∨ w=z := by decide
  have one := tr i.2 j.2 k.2 v.2 ij ki kj
  exact one.imp (Prod.ext (xv.trans xi.symm))
    (Or.imp (Prod.ext (xv.trans xj.symm)) (Prod.ext (xv.trans xk.symm)))

variable [Fintype M] [Fintype J] [Finite W]
  (h : Limit T A p home lift O t len)
include h


theorem all_three (near : Nonempty (h.fibres.Centres y))
    (kind : Triad (h.fibres.starAt y))
    (b j k : h.fibres.Arm y) (jb : j ≠ b) (kb : k ≠ b) (kj : k ≠ j)
    (z : h.fibres.Arm y) : z=b ∨ z=j ∨ z=k := by
  obtain ⟨s⟩ := h.local_star near
  have g := three_codes kind ⟨b,rfl⟩ ⟨j,rfl⟩ ⟨k,rfl⟩
    (s.injective.ne jb) (s.injective.ne kb) (s.injective.ne kj) _ ⟨z,rfl⟩
  exact g.imp (fun h => s.injective h) (Or.imp (fun h => s.injective h) (fun h => s.injective h))

theorem four (xy : x ≠ y) (near : Nonempty (h.fibres.Centres y))
    (kind : Triad (h.fibres.starAt y))
    (a i : h.fibres.Arm x) (b j k : h.fibres.Arm y)
    (same : a.val=b.val) (span : h.far x a=y)
    (ia : i ≠ a) (jb : j ≠ b) (kb : k ≠ b) (kj : k ≠ j) :
    Patch (A.oct p) x (h.far x i) (h.far y j) (h.far y k) y := by
  have away : h.far x i ≠ y := by rw [← span]; exact h.different i a ia
  have ki := Ne.symm (h.across_ne i k xy away)
  have ka : k.val ≠ a.val := fun eq => kb (Subtype.ext (eq.trans same))
  have kj' : k.val ≠ j.val := fun eq => kj (Subtype.ext eq)
  have three := h.three xy a i b j same span ia jb
  obtain ⟨R,g,_,indices⟩ := (three.pick (by simp [ki,ka,kj']) (h.arm k).1).finish
  have best : Least (A.oct p) ((Finset.univ.image home).image (asPoint A.faces))
      ((x,h.far x i)::(x,y)::(y,h.far y j)::(y,h.far y k)::R) :=
    g.perm (List.perm_middle (l₁:=[(x,h.far x i),(x,y),(y,h.far y j)]) (l₂:=R)).symm
  have nw (w : h.fibres.Arm y) : h.far y w ≠ y := by
    obtain ⟨_,_,pos,price⟩ := h.arm w
    intro eq
    rw [eq,show A.oct p y y=0 from (A.polygon.travel _).refl _] at price
    exact pos.ne price
  refine best.slide xy away (nw _) (nw _) ?_ ?_
  · intro label
    obtain ⟨r,_,eq⟩ := Finset.mem_image.mp label
    exact h.nonmark near r.val eq.symm
  · intro e he hit
    obtain ⟨r,m,rfl⟩ := indices e he
    by_contra ne
    change h.fibres.src r ≠ h.fibres.dst r at ne
    have active : h.fibres.incident y r := by
      rcases hit with f|f
      · exact .inl ⟨f.symm,fun v => ne (f.symm.trans v.symm)⟩
      · exact .inr ⟨f.symm,fun v => ne (v.trans f)⟩
    apply m
    rcases h.all_three near kind b j k jb kb kj ⟨r,active⟩ with eq|eq|eq
    · have key : r=a.val := (congrArg Subtype.val eq).trans same.symm
      simp [key]
    · have key : r=j.val := congrArg Subtype.val eq
      simp [key]
    · have key : r=k.val := congrArg Subtype.val eq
      simp [key]

end Limit

end Oct.Bridge.Rooted
