import OctFirstSix
import BridgeFixedEquality
import OctLatticeSimilarity

/-! Fixed coloured trees on weak octagonal disks. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Finset
open scoped Classical

open Oct.Lattice.Assembly
variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

variable {D : Complex V} {x : V → Vec} {o : Vec}

def centered (x : V → Vec) (o : Vec) := fun i => x i - o

omit [DecidableEq V] in
theorem rebase (x : V → Vec) (o : Vec) : Dilate 1 x (centered x o) :=
  ⟨o,fun _ => (one_smul _ _).symm⟩

theorem centered_price (g : Polygon D) (x : V → Vec) (o : Vec) (s : Finset (Label D)) :
    plain D s (centered x o) = plain D s x := by
  have path : pathDist D (dev (centered x o)) = pathDist D (dev x) := by
    funext i j
    refine intrinsic_eq (g.joined _ i j) ?_
    intro u v
    rw [Plane.dist_def,Plane.dist_def,(rebase x o).diff,one_smul]
  have key : labelDist D (dev (centered x o)) = labelDist D (dev x) :=
    funext (fun i => funext (fun j => congrFun (congrFun path _) _))
  exact congrArg (price · s) key

theorem centered_valid (g : Polygon D) (pos : Positive D (dev x)) (o : Vec) :
    Positive D (dev (centered x o)) := by
  apply (charts_iff g _).mpr
  refine ⟨(rebase x o).valid (pos.valid g),?_⟩
  rintro b hb ⟨i,j,k,e,h⟩
  apply pos.not_flat g b hb
  refine ⟨i,j,k,e,?_⟩
  simpa only [turn,dev,centered,sub_sub_sub_cancel_right] using h

theorem marked_pos (T : Mesh V) (pos : Positive T.faces (dev x))
    (S : Finset (Label T.faces)) (many : 2 ≤ S.card) :
    0 < plain T.faces S x := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp many
  have mem : j ∈ S.erase i := mem_erase.mpr ⟨Ne.symm ne,hj⟩
  have step := fixed_auxiliary pos ⟨j,mem⟩ (notMem_erase i S)
  rw [insert_erase hi] at step
  exact (mass_nonneg (plain_ultra T.polygon x) _).trans_lt step

theorem rotated_bill {F : Vec → Vec} (hf : Lattice.Move F)
    (g : Polygon D) (x : V → Vec) (s : Finset (Label D)) :
    plain D s (F ∘ x) = plain D s x := by
  have key : labelDist D (dev (F ∘ x)) = labelDist D (dev x) :=
    funext (fun i => funext (fun j => congrFun (congrFun (path_move hf g x) _) _))
  exact congrArg (price · s) key

theorem restore_original {F : Vec → Vec} (hf : Lattice.Move F)
    (s : Finset (Label D))
    (h : Single (s.image (fun i => dev (F ∘ centered x o) i.val))) :
    Single (s.image (fun i => dev x i.val)) := by
  obtain ⟨G,g,eq,_⟩ := hf.inverse
  let b : Block := ⟨o,1,zero_lt_one,G,g⟩
  have e := h.similar b
  rw [image_image] at e
  suffices q : s.image (b.place ∘ fun i => dev (F ∘ centered x o) i.val) =
      s.image (fun i => dev x i.val) by rwa [q] at e
  apply image_congr
  intro i _
  apply Plane.ext
  change o + (1:ℝ) • G (F (x i.val-o)) = x i.val
  rw [eq _,one_smul]
  abel

end Oct.FixedType
