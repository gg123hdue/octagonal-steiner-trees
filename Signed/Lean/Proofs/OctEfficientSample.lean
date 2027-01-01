import OctWidthCount
import OctWidthOrdinary
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Oct.Narrow.Efficient
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Proximity Oct.NearBlocks Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w h : V} {m : ℝ}


variable {n : ℕ}

open Oct.Model Metric

open Oct.Narrow.Width

abbrev Sampling (P Q : List Block) (D S : ℝ) := Covers P Q D (S-51*D)

theorem sample {x : Plane} {d : V} {l k : ℝ} (s : Sampling P Q D S)
    (ray : Shot P x d l) (nd : N d = 1) (hl : 0 < l)
    (lo : 49*D < k) (hi : S-2*D < l-k) :
    ∃ i, k ≤ i ∧ i ≤ k+(S-51*D) ∧ ∃ a ∈ Q, 64*D < a.scale ∧
    ∃ y d1 l1 k1, hub a (go y d1 l1) ∧ Link a y (go y d1 l1) ∧
      Compass d1 ∧ N d1=1 ∧ 0 < l1 ∧ 0≤k1 ∧ k1≤l1 ∧ dist (go x d i) (go y d1 k1) ≤ D := by
  obtain ⟨i,lo,hi,a,ma,c,y,hy,v⟩ := s ray nd hl lo (by linarith)
  rw [← ink_one] at hy
  obtain ⟨b,mb,j,f,ll,t,g,h,u,n,r,a',b',eq⟩ := edge_oriented hy
  obtain rfl := List.mem_singleton.mp mb
  rw [eq] at v
  exact ⟨i,lo,hi,_,ma,c,j,f,ll,t,g,h,u,n,r,a',b',v⟩

def FarTip (P : List Block) (x : Plane) (w : V) (S : ℝ) :=
  ∃ b ∈ P, 7*S < b.scale ∧ ∃ z y, z ∈ b.sites ∧ (z,y) ∈ b.rods ∧
    dist x z ≤ S ∧ ∃ e : ℝ, 0 < e ∧ y.pt-z.pt=e • w

theorem two_far (q : Layout t B Q)
    (f1 : FarTip Q x f D) (f2 : FarTip Q x g D) (off : dot f g = 0) (nf : N f=1)
    (ng : N g=1) (ne : f ≠ g) : False := by
  obtain ⟨b,mb,lb,z,y,zs,mem,p,i,hi,eq⟩ := f1
  obtain ⟨c,mc,lc,z',y',zs',mem',p',j,hj,eq'⟩ := f2
  have bound : dist z z' ≤ 2*D := by
    linarith [dist_triangle z x z',dist_comm z x]
  by_cases same : b=c
  · subst c
    have fix : z=z' := by
      by_contra bad
      have lo := b.spacing _ zs _ zs' bad
      linarith [lb,dist_nonneg (x:=z) (y:=z')]
    subst z'
    have u := only_tip zs (.inl mem) (.inl mem')
    exact ne (go_unique nf ng hi hj ((go_eq eq).symm.trans (u.trans (go_eq eq')))).1
  have orth : dot (y.pt-z.pt) (y'.pt-z'.pt) = 0 := by
    rw [eq,eq']
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at off ⊢
    linear_combination (i*j)*off
  have bad := Precise.near_perp q.incidence mb mc same zs zs' mem mem' orth
  have high := mul_le_mul_of_nonneg_right (show 2+r ≤ 7/2 by linarith [r_hi])
    (dist_nonneg (x:=z) (y:=z'))
  rcases min_choice b.scale c.scale with u|u <;> rw [u] at bad <;>
    linarith [lb,lc,dist_nonneg (x:=z) (y:=z')]

theorem rod_annulus (p : Layout s A P) (ma : a ∈ P) (v : Frame a x d f g k)
    (big : 22*S < a.scale) (qp : Near Q P D) (hd : 0 < D) (ds : 51*D ≤ S)
    (mb : b ∈ Q) (w : hub b y) (size : 16*D < b.scale)
    (far : 8*D < dist x y) (room : dist x y ≤ a.scale/4-9*D) : False := by
  obtain ⟨z,hz,eq⟩ := qp _ (vertex_in (show Hub Q y from ⟨_,mb,w⟩).vertex)
  obtain ⟨i,h,j,hj,rfl⟩ := frame_ray p ma v hz (by linarith [dist_triangle x y z])
  obtain ⟨_,n,l,lo,e⟩ := frame_compass ma v h
  have price := go_dist x n hj
  have up := dist_triangle x (go x i j) y
  rw [dist_comm x (go x i j),price,dist_comm (go x i j) y] at up
  have down := dist_triangle (go x i j) y x
  rw [price,dist_comm (go x i j) y,dist_comm y x] at down
  exact strip_cross p qp hd e n (by linarith) mb w size (by rw [dist_comm];exact eq)
    (by linarith only [up,down,eq,ds,hd,lo,big,room,far])
    (by linarith only [up,down,eq,ds,hd,lo,big,room,far])



end Oct.Narrow.Efficient
#print axioms Oct.Narrow.Efficient.sample
#print axioms Oct.Narrow.Efficient.two_far
