import OctLatticeGermTight

/-!
Partial chords at a seam remain straight, with no dependence on positivity.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

namespace Germ

open Finset Marked
open Motion (XY Mesh mix)
open Motion.Tilt (base)
open Extremal (dev)
open Smooth (G)
open scoped Classical

variable {V W : Type} [DecidableEq V] [DecidableEq W] {D C L R : Complex V}
    {E : Complex W} {p : V → XY} {q : W → XY}

theorem piece_factor (a b : XY) (eq : G 0 (a+b) = G 0 a + G 0 b) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, a = t • (a+b) := by
  by_cases l : a = 0
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [l,zero_smul]⟩
  by_cases r : b = 0
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by rw [r,one_smul,add_zero]⟩
  have x := Smooth.G_pos 0 l
  have y := Smooth.G_pos 0 r
  have z := add_pos x y
  let t := G 0 a / (G 0 a + G 0 b)
  have h : 0 < t := div_pos x z
  have k : t < 1 := (div_lt_one z).mpr (lt_add_of_pos_right _ y)
  have e : G 0 a = t * (G 0 a + G 0 b) := (div_mul_cancel₀ _ z.ne').symm
  exact ⟨t,⟨h.le,k.le⟩,Motion.equality_part 0 z h k e (by rw [sub_mul,one_mul,←e];ring) eq⟩

namespace Forked
variable (F : Forked D L R p) {u v : Point D} {z x : Label D}

theorem add_coords (u : Point D) : coord p (F.left.pr u) + coord p (F.right.pr u) =
    coord p u + p F.left.pole.val := by
  rcases F.either u with h|h
  · rw [show coord p (F.right.pr u) = coord p u from F.rev.kept_coord (F.rev.radius h),h,at_mark,add_comm]
  · rw [F.kept_coord (F.radius h),h,at_mark,F.pole]

theorem chord (h : Chord p u v) :
    Chord p (F.left.pr u) (F.left.pr v) ∧
      ∃ t ∈ Set.Icc (0:ℝ) 1, coord p (F.left.pr u) - coord p (F.left.pr v) =
        t • (coord p u - coord p v) := by
  let a := coord p (F.left.pr u) - coord p (F.left.pr v)
  let b := coord p (F.right.pr u) - coord p (F.right.pr v)
  have sum : a+b = coord p u - coord p v := by
    unfold a b
    rw [sub_add_sub_comm,F.add_coords,F.add_coords]
    abel
  have w := F.tests u v
  rw [show gauge D p u v = _ from h,←sum] at w
  have a₁ := lower F.left.ok (F.left.pr u) (F.left.pr v)
  have b₁ := lower F.right.ok (F.right.pr u) (F.right.pr v)
  have eq := le_antisymm (Smooth.G_add_le 0 a b) ((add_le_add a₁ b₁).trans w)
  obtain ⟨t,ht,z⟩ := piece_factor _ _ eq
  rw [sum] at z
  refine ⟨le_antisymm ?_ a₁,t,ht,z⟩
  exact le_of_add_le_add_right ((add_le_add le_rfl b₁).trans (w.trans_eq eq))

end Forked

end Germ

end
end Oct.Lattice
