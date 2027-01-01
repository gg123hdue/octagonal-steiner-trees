import MarkedPendant
import MarkedPledge

/-! Positive tips make a normalized equality witness proper on the
metric quotient of any of the auxiliary subcomplexes. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.MST Oct.Arbor
open scoped Classical
variable {V M J : Type} [DecidableEq V] {D : Complex V} {p : V → XY}

structure Safe (D : Complex V) (p : V → XY) : Prop where
  solid : Solid D (dev p)
  bound : ∀ S, alpha * plain D S p ≤ cost D S p

theorem Tested.safe (d : Tested D p) (g : Solid D (dev p)) : Safe D p :=
  ⟨g,fun s => Tested.lower d alpha_pos.le alpha_lt_one.le
    (fun h v _ => marked_disk h v _) (le_refl s.card)⟩

theorem Piece.safe (d : Piece D (dev p)) : Safe D p := Tested.safe d.tested d.solid

variable [Fintype M] [Fintype J] {A : Tree M J} {a : Option M → Label D}
  {s : ℝ} {l : M ⊕ J → ℝ} {f : Tree.Node M J → Point D}

omit [Fintype J] in
theorem Carried.images (u : Carried A D a p s l f) :
    (stamp a).image (asPoint D) = univ.image (f ∘ leaf) := by
  rw [stamp,image_image,show asPoint D ∘ a = f ∘ leaf from funext fun i => (u.mark i).symm]

theorem Earned.paid (w : Earned A D a p s l) (g : Safe D p)
    (u : Carried A D a p s l f) : weight (pathDist D (dev p)) (A.net f) = 1 := by
  rw [A.net_weight,←w.one]
  exact sum_congr rfl fun e _ => u.distance g.solid w.lo w.hi w.nonneg _

theorem Earned.min (w : Earned A D a p s l) (g : Safe D p)
    (u : Carried A D a p s l f) :
    Least (pathDist D (dev p)) ((stamp a).image (asPoint D)) (A.net f) := by
  refine ⟨g.solid.travel,?_,(w.paid g u).le.trans (w.value.trans (g.bound _))⟩
  rw [u.images]
  intro x hx y hy
  obtain ⟨b,_,rfl⟩ := mem_image.mp hx
  obtain ⟨c,_,rfl⟩ := mem_image.mp hy
  exact (A.connected f _).symm.trans (A.connected f _)

theorem Earned.tip_away (w : Earned A D a p s l) (g : Safe D p)
    (u : Carried A D a p s l f) (tips : Tips A l)
    (i : Option M) (k : Tree.Node M J) (ne : k ≠ leaf i) :
    0 < pathDist D (dev p) (asPoint D (a i)) (f k) := by
  have cover : ∀ x ∈ (stamp a).image (asPoint D), ∃ j, f (leaf j) = x := by
    rw [u.images]
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact ⟨j,rfl⟩
  rw [← u.mark]
  have len := u.distance g.solid w.lo w.hi w.nonneg (leafKey A i)
  exact ((tips i).trans_eq len.symm).trans_le
    (tip_bound (A:=A) (F:=f) g.solid.travel (w.min g u).minimum cover i k ne)

theorem Earned.distinct (w : Earned A D a p s l) (g : Safe D p)
    (tips : Tips A l) : Function.Injective a := by
  obtain ⟨f,u⟩ := w.witness
  intro i j e
  by_contra ne
  have pos := w.tip_away g u tips i (leaf j) (leaf_injective.ne (Ne.symm ne))
  rw [u.mark,e,g.solid.travel.refl] at pos
  exact lt_irrefl _ pos

end Oct.Marked
