import OctLatticeProtocol
import OctLatticeFixedCore

/-!
Recover arbitrary scales, origins and full unoriented rod multiplicities.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

/-- The same orientation, origin and positive scale act on every model
vertex, including the auxiliary junctions. -/
def Block.after (g f : Block) : Block :=
  ⟨g.base + g.scale • g.orient f.base,g.scale * f.scale,mul_pos g.pos f.pos,
    fun v => g.orient (f.orient v),g.symmetry.comp f.symmetry⟩

theorem Block.compose (g f : Block) (x : Plane) :
    (g.after f).place x = g.place (f.place x) := by
  apply Plane.ext
  simp only [Block.after,Block.place,g.symmetry.add_eq,g.symmetry.scalar,smul_add,
    mul_smul,add_assoc]

theorem Block.shifted (g f : Block) : (g.after f).sites = f.sites.image g.place := by
  rw [Block.sites,Block.sites,image_image]
  exact congrArg (fun u => Six.terminals.image u) (funext fun x => g.compose f x)

theorem Single.similar {s : Finset Plane} (h : Single s) (g : Block) :
    Single (s.image g.place) := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨g.after b,g.shifted b⟩

theorem Single.dilate {V : Type} [DecidableEq V] {D : Complex V} {x y : V → Extremal.Vec}
    {M : Finset (Label D)} {a : ℝ}
    (h : Single (M.image (fun i => Extremal.dev x i.val)))
    (d : Extremal.Dilate a x y) (ha : 0 < a) :
    Single (M.image (fun i => Extremal.dev y i.val)) := by
  obtain ⟨b,e⟩ := d
  let g : Block := ⟨-(a • b),a,ha,id,.base⟩
  have k := h.similar g
  rw [image_image] at k

  have t : (g.place ∘ (fun i : Label D => Extremal.dev x i.val)) =
      (fun i => Extremal.dev y i.val) := by
    funext i
    apply Plane.ext
    change -(a • b) + a • x i.val = y i.val
    rw [e,smul_sub,sub_eq_add_neg,add_comm]
  rwa [t] at k

open Bridge.Rooted

theorem restore_scaled {M J : Type} [Fintype M] [Fintype J] {A : Motion.Tree M J}
    {s t c : ℝ} {l : M ⊕ J → ℝ} (v : ℝ × ℝ) (pt : 0 < t) (pc : 0 < c)
    (h : Rigid A (A.nodePoint s (c • l))) :
    ∃ b : Block, b.scale = t/c ∧
      b.sites = univ.image (fun i => restored (A.nodePoint s l) v t (leaf i)) ∧
      ((A.net (restored (A.nodePoint s l) v t)).map Bridge.segment).Perm
        (b.rods.map Bridge.segment) := by
  have r := restore h v (div_pos pt pc)
  have eq : restored (A.nodePoint s (c • l)) v (t/c) = restored (A.nodePoint s l) v t := by
    funext i
    apply Plane.ext
    simp only [restored,scaled_node,smul_smul,div_mul_cancel₀ t pc.ne']
  rwa [eq] at r

end Assembly

end
end Oct.Lattice
