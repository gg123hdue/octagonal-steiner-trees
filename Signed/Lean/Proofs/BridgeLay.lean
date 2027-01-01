import BridgeShaft
import BridgeIntrinsic
/-! From actual tangent rays at either pure endpoint to the search coordinates and the physical octagonal costs. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)

open RealGeometry (unitPoint)
variable {M J : Type} {T : Topology M J}
variable {s : ℝ} {k : ℕ} {f : Frame r s k}
variable {e : M ⊕ J} {x y : Node M J}

def scaled (z : V) : Pt ℝ := ⟨40*z.1,40*z.2⟩
def rate (c : Colour) (d : ℝ) := if c.val=1 then u*(40*d) else 40*d

theorem unit_scaled (z : V) : unitPoint (scaled z)=z := by
  ext <;> simp [scaled,unitPoint]

theorem scaled_unit (z : Pt ℝ) : scaled (unitPoint z)=z := by
  apply Pt.eq <;> simp [scaled,unitPoint] <;> ring

theorem scaled_sub (z w : V) : (scaled z).minus (scaled w)=scaled (z-w) := by
  apply Pt.eq <;> simp [scaled,Pt.minus,mul_sub]

theorem rate_positive (c : Colour) {d : ℝ} (hd : 0 < d) : 0 < rate c d := by
  have a : 0 < (40:ℝ)*d := mul_pos (by norm_num) hd
  unfold rate
  split
  · exact mul_pos u_pos a
  · exact a

theorem rate_price (c : Colour) (d : ℝ) : fee r c.val (rate c d) = 40*d := by
  unfold fee rate
  split
  · rw [←mul_assoc,show r*u=1 by unfold u;nlinarith only [r_sq],one_mul]
  · rfl

theorem scaled_ray (c : Colour) (d : ℝ) (p : Bool) :
    scaled (((if p then 1 else -1)*d) • ray 0 c) = (arm c.val (rate c d)).face p := by
  cases p <;> fin_cases c <;> apply Pt.eq <;>
    norm_num [scaled,ray,arm,rate,Pt.face,Pt.rev] <;> ring

structure Pose (T : Topology M J) where
  pivot : Node M J
  t : ℝ
  mode : t=0 ∨ t=1
  ref : Bool
  translate : V
  len : M ⊕ J → ℝ
  positive : ∀ e, 0 < len e

namespace Pose
variable (P : Pose T)

def ink := palette P.t P.ref
def sign (x : Node M J) := Rooted.positive T P.pivot x
def point (x : Node M J) := scaled
  (P.translate + rectify T P.pivot P.t P.ref (T.nodePoint P.t P.len x))
def amount (e : M ⊕ J) := rate (P.ink (T.colour e)) (P.len e)
def tag (e : M ⊕ J) := paint T P.ink e

theorem top : P.sign P.pivot = true := by simp [sign,Rooted.positive,polarity_unit]
theorem sign_opposite (h : Across T e x y) : P.sign y = !P.sign x := h.opposite _
theorem valid (e : M ⊕ J) : P.tag e < 3 := (P.ink _).isLt
theorem pos (e : M ⊕ J) : 0 < P.amount e := rate_positive _ (P.positive e)
theorem scalar (e : M ⊕ J) : fee r (P.tag e) (P.amount e) = 40 * P.len e :=
  rate_price _ _

theorem vector (h : Across T e x y) :
    (P.point y).minus (P.point x) = (arm (P.tag e) (P.amount e)).face (P.sign x) := by
  rw [point,point,scaled_sub,add_sub_add_left_eq_sub,
    ←(rectify_move T P.pivot P.t P.ref).sub,h.vector,rectify,standard_smul,
    pure _ _ P.mode,smul_smul,←mul_assoc,sign_value]
  exact scaled_ray _ _ _

theorem cost (h : Across T e x y) :
    oct r ((P.point y).minus (P.point x))=40*P.len e := by
  rw [P.vector h,oct_arm (P.pos _),P.scalar]

def draw (name : Option M → Disk.Idx) : Limb M J → Tree ℝ
  | .tip e i => .mark (P.tag e) (name i)
  | .fork e j l v => .joint (P.tag e) (P.point (joint j))
      (P.amount l.key) (P.amount v.key) (draw name l) (draw name v)

variable {P} {name : Option M → Disk.Idx}
def Located (P : Pose T) (f : Frame r s k) (name : Option M → Disk.Idx) :=
  ∀ i, unitPoint (f.atIdx (name i)) = unitPoint (P.point (leaf i))

variable {a b : Limb M J}

theorem root (fit : P.Located f name) (a : Limb M J) :
    (P.draw name a).root f=P.point a.root := by
  cases a with
  | tip e i =>
    have h := congrArg scaled (fit i)
    rw [scaled_unit,scaled_unit] at h
    exact h
  | fork => rfl

theorem colour (P : Pose T) (name : Option M → Disk.Idx) (a : Limb M J) :
    (P.draw name a).col=P.tag a.key := by cases a <;> rfl

theorem marks (P : Pose T) (name : Option M → Disk.Idx) (a : Limb M J) :
    (P.draw name a).labels=a.marks.map name := by
  induction a with
  | tip => rfl
  | fork _ _ _ _ l v => rw [draw,Tree.labels,Limb.marks,List.map_append,l,v]

theorem count (P : Pose T) (name : Option M → Disk.Idx) (a : Limb M J) :
    (P.draw name a).count=a.marks.length := by rw [Tree.count,marks,List.length_map]

theorem pure_tree (fit : P.Located f name) {z : Node M J} (h : Track T P.ink z a) :
    (P.draw name a).Pure f (P.sign a.root) := by
  induction h with
  | @tip e i _ _ => exact P.valid e
  | @fork e j l v _ _ order left right il iv =>
    rw [draw,Tree.Pure,Limb.root,P.colour,P.colour,P.root fit,P.root fit]
    rw [P.sign_opposite left.link.rev] at il
    rw [P.sign_opposite right.link.rev] at iv
    exact ⟨P.valid e,order.1,order.2,P.pos _,P.pos _,
      P.vector left.link.rev,P.vector right.link.rev,il,iv⟩
end Pose

end Oct.Bridge.Rooted
