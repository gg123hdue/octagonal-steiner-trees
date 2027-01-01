import OctWidthShade
import OctWidthSlim
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Narrow.Width
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Proximity Oct.NearBlocks Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w h : V} {m : ℝ}


variable {n : ℕ}

open Oct.Model Metric


theorem image_price (b : Block) (x y : Plane) :
    |dot (b.orient shade) x.pt-dot (b.orient shade) y.pt| ≤ dist x y := by
  have bound (x y : Plane) : dot (b.orient shade) x.pt - dot (b.orient shade) y.pt ≤ dist x y := by
    rw [← Lattice.dot_sub,Plane.dist_def]
    obtain ⟨F,hf,_,onto⟩ := b.symmetry.inverse
    rw [← onto (x.pt-y.pt),Joint.isometry b.symmetry,b.symmetry.norm]
    exact shade_price _
  exact abs_le.mpr ⟨by linarith only [bound y x,dist_comm x y], bound x y⟩

theorem angle_budget (sb : Slim b (b.orient d) D) (e : d=compass 3 ∨ d=compass 7) :
    b.scale*(2*r-1) < 7/2*D := by
  have hi := slim_span sb (show p₅ ∈ Model.six by simp [Model.six])
    (show p₀ ∈ Model.six by simp [Model.six])
  suffices h : 2*r-1 < 7/4*|det d (p₅.pt-p₀.pt)| by
    linarith only [hi,mul_lt_mul_of_pos_left h b.pos]
  rcases e with rfl|rfl
  · apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num))
    norm_num [det,compass,u,p₅,p₀,Model.b,Model.c]
    linarith [r_sq,show r < 1415/1000 by nlinarith [r_lo,r_sq]]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  norm_num [det,compass,u,p₅,p₀,Model.b,Model.c]
  linarith [r_sq,show r < 1415/1000 by nlinarith [r_lo,r_sq]]

theorem price_go (x : Plane) (d f : V) (i j : ℝ) :
    dot f (go x d i).pt-dot f (go x d j).pt=(i-j)*dot f d := by
  simp only [go,Lattice.dot_add,scalar_dot]
  ring

theorem budget_shade (sb : Slim b (b.orient d) D) (e : d=compass 3 ∨ d=compass 7)
    (my : y ∈ part b) (mz : z ∈ part b)
    (cy : dist (go x (b.orient d) k) y ≤ D) (cz : dist (go x (b.orient d) l) z ≤ D) :
    |k-l| < 11/2*D := by
  have exact1 : |dot shade d|=1 := by
    rcases e with rfl|rfl
    · rw [show dot shade (compass 3) = 1 by norm_num [shade,q,compass,u,dot];linarith [r_sq], abs_one]
    rw [show dot shade (compass 7) = -1 by norm_num [shade,q,compass,u,dot];linarith [r_sq], abs_neg,abs_one]
  have i := part_interval my
  have j := part_interval mz
  rw [Lattice.dot_sub] at i j
  have u := abs_le.mp ((image_price b _ _).trans cy)
  have v := abs_le.mp ((image_price b _ _).trans cz)
  have small := angle_budget sb e
  have pe := congrArg abs (price_go x (b.orient d) (b.orient shade) k l)
  rw [Joint.isometry b.symmetry,abs_mul,exact1,mul_one] at pe
  rw [← pe,abs_lt]
  constructor <;> linarith only [small,i,j,u,v]

theorem budget_tick (hb : Slim b d D) (hd : Compass d) (nd : N d = 1)
    (my : y ∈ part b) (mz : z ∈ part b) (cy : dist (go x d k) y ≤ D) (cz : dist (go x d l) z ≤ D) :
    |k-l| < 11/2*D := by
  obtain ⟨g,hg,rfl⟩ := pull b.symmetry hd
  rcases wide_or_else hg with e|e|⟨i,mi,j,mj,wide⟩
  · exact budget_shade hb (.inl e) my mz cy cz
  · exact budget_shade hb (.inr e) my mz cy cz
  have size := slim_span hb mi mj
  have span := mul_lt_mul_of_pos_left wide b.pos
  rw [← go_gap x nd]
  linarith only [cy,cz,span,size,part_sharp my mz,dist_triangle (go x (b.orient g) k) y (go x (b.orient g) l),
    dist_triangle_right y (go x (b.orient g) l) z]

end Oct.Narrow.Width
#print axioms Oct.Narrow.Width.budget_tick
