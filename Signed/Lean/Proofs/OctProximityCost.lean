import OctProximitySurvey
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Proximity
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D S m : ℝ} {c : Block}
def Giant (a : Block) (S : ℝ) := 536870912*S < a.scale
def Medium (b : Block) (S : ℝ) := 16384*S < b.scale
theorem Giant.medium (p : Giant a S) (h : 0 < S) : Medium a S := by unfold Giant at p;unfold Medium;linarith
theorem Medium.sample (p : Medium b S) (hd : 0 < D) (hs : D ≤ S) : 64*D < b.scale := by
  unfold Medium at p;linarith
theorem Medium.tip (p : Medium b S) (v : Frame b x d f g k) (hd : 0 < S) : 4096*S < k := by
  unfold Medium at p;linarith [v.low.1]

theorem wide_fit (p : Layout s A P) (q : Layout t B Q)
    (ma : a ∈ P) (j : Frame a x d f g k) (pq : Near P Q D) (qp : Near Q P D)
    (survey : Survey P Q D S)
    (la : Giant a S) (hd : 0 < D) (ds : D ≤ S) :
    ∃ y, dist x y ≤ 128*S ∧ ∃ b ∈ Q, Medium b S ∧ ∃ m, Frame b y d f g m ∨ Frame b y d g f m := by
  obtain ⟨y,close,b,mb,lq,e⟩ := find_wide p q ma j la survey qp hd ds
  obtain ⟨d',f',g',m,u⟩ := e.frame
  have sub := fun w => ray_match q (Near.raise pq ds) (hd.trans_le ds) ma mb j u close (la.medium (hd.trans_le ds)) lq (w:=w)
  obtain ⟨rfl,e⟩ := j.geom.align u.geom sub
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,close,_,mb,lq,m,.inl u⟩
  exact ⟨_,close,_,mb,lq,m,.inr u⟩


theorem cost_edge (p : Layout s A P) (qp : Near Q P D) (hd : 0 < D) (ds : D ≤ S)
    (ray : Shot P x d l) (nd : N d=1) (hl : 0 < l)
    (mb : b ∈ Q) (w : hub b (go y d k)) (size : Medium b S)
    (base : dist x y ≤ 128*S) (lo : 160*S < k) : l ≤ k+160*S := by
  by_contra! bad
  exact no_middle p qp hd ray nd hl mb w (size.sample hd ds) (by rw [shift_dist];exact base)
    lo (by linarith) ds

theorem rail_cost (p : Layout s A P) (qp : Near Q P D) (hd : 0 < D) (ds : D ≤ S)
    (mb : b ∈ Q) (w : Frame b y d f g m) (size : Medium b S)
    (base : dist x y ≤ 128*S) (i : Shot P x f l) (hl : 0 < l) : l ≤ long b.scale+160*S := by
  obtain ⟨_,_,_,u⟩ := w.beyond
  exact cost_edge p qp hd ds i w.geom.nf hl mb u.point size base
    (by have j : 16384*S < b.scale := size;linarith [half_lt b.pos])

theorem wide_price (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D)
    (ma : a ∈ P) (mb : b ∈ Q) (v : Frame a x d f g k) (u : Frame b y d f g m)
    (pa : Medium a S) (pb : Medium b S) (base : dist x y ≤ 128*S) : |a.scale-b.scale| ≤ 512*S := by
  have left := rail_cost p qp hd ds mb u pb base (v.railShot ma) (long_pos a.pos)
  have right := rail_cost q pq hd ds ma v pa (by rw [dist_comm];exact base)
    (u.railShot mb) (long_pos b.pos)
  rw [abs_le]
  have h : 1/2 < (1+r)/4 := by linarith [r_lo]
  unfold long at left right
  constructor
  · by_contra! bad;nlinarith only [bad,right,h,hd,ds,hd.trans_le ds]
  by_contra! bad;nlinarith only [bad,left,h,hd,ds,hd.trans_le ds]
end Oct.Proximity
#print axioms Oct.Proximity.wide_fit
#print axioms Oct.Proximity.wide_price
