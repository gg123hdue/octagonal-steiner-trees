import OctSoloRods

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

variable {F : V → V} {g i j : ℕ} {x z : Plane} {a b : Block} {e : Bool} {D : ℝ}

theorem signed_move (e : Bool) : Move (sign e) := by
  cases e
  · exact Move.base
  exact neg_move

theorem move_signed (m : Move F) (e : Bool) (x : V) : F (sign e x)=sign e (F x) := by
  cases e
  · rfl
  change F (-x) = -F x
  simpa [m.zero_eq] using (m.sub 0 x)

theorem sign_twice (e : Bool) (x : V) : sign e (sign e x)=x := by cases e <;> simp [sign]

def node (a : Block) (e : Bool) (j : ℕ) := a.place (fid (index e j))

theorem node_shift (m : Move F) (turning : ∀ v, F (a.orient v) = sign e (act g v))
    (hj : j<10) (z : Plane) :
    rel F z (node a e j) =
      rel F z (node a e 0) + a.scale • act g (fid j).pt := by
  have h : (node a e j).pt =
      (node a e 0).pt + a.scale • a.orient (sign e (fid j).pt) := by
    unfold node
    dsimp only [Block.place]
    rw [point_index e hj,a.symmetry.add_eq,smul_add,add_assoc]
  have k (v : V) : F (a.orient (sign e v)) = act g v := by
    rw [move_signed a.symmetry,move_signed m,turning,sign_twice]
  rw [rel,h,show ∀ x y z : V, x+y-z=x-z+y from fun x y z => by abel,
    m.add_eq,m.scalar,k]
  rfl

def oriented (F : V → V) (e : Bool) (a : Block) (g : ℕ) :=
  ∀ v, F (a.orient v) = sign e (act g v)

theorem first_node (m : Move F) (turning : oriented F e a 0)
    (hj : j<10) (hi : i<3) :
    (a.scale/16) • readV (cardPt g i false j) = rel F (node a e i) (node a e j) := by
  have diff :
      rel F (node a e i) (node a e j) =
        rel F (node a e i) (node a e j) - rel F (node a e i) (node a e i) := by
    simp [rel,m.zero_eq]
  rw [diff,node_shift m turning hj,node_shift m turning (show i<10 by omega),
    add_sub_add_left_eq_sub]
  have idv (v : V) : act 0 v = v := rfl
  simp only [idv,cardPt,Bool.false_eq_true,ite_false,read_add,read_sub,raw_eq]
  module

def build (F : V → V) (a b : Block) (z : Plane) (e : Bool) (D : ℝ) : Config :=
  ⟨a.scale/16,b.scale/16,(rel F z (node b e 0)).1,(rel F z (node b e 0)).2,D/5⟩

structure Placement (a b : Block) (z : Plane) (F : V → V) (u v : Bool)
    (g i : ℕ) (p : Config) : Prop where
  rot : Move F
  lg : g < 8
  li : i < 3
  first : ∀ j < 10, atPt g i p false j = rel F z (node a u j)
  second : ∀ j < 10, atPt g i p true j = rel F z (node b v j)

theorem place_both (a b : Block) (hz : z∈a.sites) (pos : 0 < D) :
    ∃ F u v g i p, Placement a b z F u v g i p ∧ p.pos ∧ 5*p.d=D := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨j,hj,rfl⟩ := (coded_tip x).mp hx
  obtain ⟨i,hi,e,rfl⟩ := reverse_index j hj
  obtain ⟨f,m,inv,_⟩ := a.symmetry.inverse
  let F := sign e ∘ f
  have fm : Move F := (signed_move e).comp m
  have qa : oriented F e a 0 := by
    intro y
    change sign e (f (a.orient y))=sign e y
    rw [inv y]
  obtain ⟨g,hg,v,qb⟩ := action_complete (fm.comp b.symmetry)
  let p := build F a b (node a e i) v D
  refine ⟨F,e,v,g,i,p,⟨fm,hg,hi,fun j h => first_node fm qa h hi,?_⟩,?_,?_⟩
  · intro k hk
    rw [node_shift fm (show oriented F v b g from qb) hk]
    change rel F (node a e i) (node b v 0) + (b.scale/16) • readV (permute g (raw k)) =
      rel F (node a e i) (node b v 0) + b.scale • act g (fid k).pt
    rw [action,smul_smul,show b.scale/16*(16:ℝ)=b.scale by ring]
  · exact ⟨div_nonneg a.pos.le (by norm_num),div_nonneg b.pos.le (by norm_num),
      div_pos pos (by norm_num)⟩
  · simp only [p,build]
    ring

end Oct.One
#print axioms Oct.One.place_both
