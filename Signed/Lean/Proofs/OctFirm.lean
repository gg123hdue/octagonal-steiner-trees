import OctFirmLeaf

/-! A nearby matched terminal has the same leaf status on the two sides. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Firm
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model
variable {i j : Plane}


theorem arm_length_bound (lp : Room P D) (ma : a ∈ P)
    (e : Link a x y) : 20*D ≤ dist x y := by
  linarith [block_floor e,lp _ ma]

theorem leaf_axis (p : Layout s A P) (hd : 0<D)
    (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (leaf : Leaf P x) (ma : a ∈ P) (tip : x ∈ a.sites)
    (e : Link a x (go x d k)) (nd : N d=1) (kd : 0<k)
    (mb : b ∈ Q) (e' : Link b y (go y f l)) (nf : N f=1) (lf : 0<l)
    (close : dist x y ≤ 3*D) : f=d := by
  have rod : Shot Q y f l := ⟨_,mb,e'⟩
  have lim := arm_length_bound lq mb e'
  rw [dist_comm,go_dist _ nf lf.le] at lim
  have pos : 0 ≤ 10*D := by linarith
  obtain ⟨v,mv,near⟩ := qp _ (on_rail rod lf pos (by linarith))
  have gap0 : dist x v < 20*D := by
    linarith [dist_triangle x y v,dist_triangle y (go y f (10*D)) v,dist_comm y (go y f (10*D)),
      go_dist y nf pos]
  obtain ⟨c,mc,t,link,mem⟩ := ball_safe p (show Shot P x d k from ⟨_,ma,e⟩).vertex lp mv gap0
  obtain rfl := leaf a ma tip c mc (marks p mc (p.tree.cover.member ma tip) link.here)
  rw [only_tip tip link e] at mem
  obtain ⟨h,o,_,rfl⟩ := inside_ray mem kd
  have gap : N ((10*D) • f - h • d) < 2*(10*D)/3 := by
    have add := N_add_le ((go y f (10*D)).pt-(go x d h).pt) (x.pt-y.pt)
    rw [show (go y f (10*D)).pt-(go x d h).pt+(x.pt-y.pt) =
      (10*D) • f - h • d by simp only [go];abel] at add
    rw [Plane.dist_def] at close near
    linarith only [add,near,close,hd]
  obtain same|opp := line_sharp (compass_shot rod nf lf)
    (compass_shot (show Shot P x d k from ⟨_,ma,e⟩) nd kd) (by linarith : 0<10*D) gap
  · exact same
  rw [opp,smul_neg,show -((10*D) • d)-h • d= -((10*D) • d + h • d) by abel,
    ← add_smul,N_neg,N_smul,abs_of_nonneg (add_nonneg pos o),nd] at gap
  linarith

theorem Leaf.transfer (leaf : Leaf P x) (p : Layout s A P) (q : Layout t B Q)
    (hd : 0<D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (hx : x ∈ s) (close : dist x y ≤ 3*D) : Leaf Q y := by
  obtain ⟨a,ma,tip⟩ := (p.tree.cover _).mp hx
  obtain ⟨z,rod⟩ := short_set tip
  obtain ⟨d,_,nd,dir0⟩ := compass_link (.inl rod : Link a x z)
  have pos : 0 < dist x z := by
    linarith [block_floor (.inl rod : Link a x z),a.pos]
  have orient {b : Block} (mb : b ∈ Q) (site : y ∈ b.sites) :
      ∃ k, 0 < k ∧ Link b y (go y d k) := by
    obtain ⟨u,edge⟩ := short_set site
    obtain ⟨f,_,nf,dir⟩ := compass_link (.inl edge : Link b y u)
    have h : 0 < dist y u := by linarith [block_floor (.inl edge : Link b y u),b.pos]
    have cast : Link b y (go y f (dist y u)) := by rw [← dir];exact .inl edge
    have eq := leaf_axis p hd qp lp lq leaf ma tip (by rw [← dir0];exact .inl rod) nd pos mb cast nf h close
    exact ⟨_,h,by rw [← eq];exact cast⟩
  intro b mb tip1 c mc tip2
  obtain ⟨l,h,u⟩ := orient mb tip1
  obtain ⟨m,g,v⟩ := orient mc tip2
  have eq := (show Shot Q y d l from ⟨_,mb,u⟩).unique q ⟨_,mc,v⟩ nd h g
  subst m
  have j := ((edges_at u).resolve_left (fun j => j.free tip1)).2.2
  exact j.unique q mb (show Link b (go y d l) y from Or.symm u).here mc
    (show Link c (go y d l) y from Or.symm v).here

theorem Fit.leaf_left (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (mb : b ∈ Q) {c : Block} (same : c.sites=b.sites)
    (e : Fit a c D) (hi : i ∈ Model.six) (left : Leaf P (a.place i)) :
    dist (a.place i) (c.place i) ≤ D :=
  e.leaf p q hd pq qp lp lq ma mb same hi left
    (left.transfer p q hd qp lp lq (p.tree.cover.member ma (site _ hi)) (e.ends _ hi))

theorem Fit.leaf_right (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (mb : b ∈ Q) {c : Block} (same : c.sites=b.sites)
    (e : Fit a c D) (hi : i ∈ Model.six) (right : Leaf Q (c.place i)) :
    dist (a.place i) (c.place i) ≤ D := by
  have mark : c.place i ∈ b.sites := by rw [← same];exact site _ hi
  exact e.leaf p q hd pq qp lp lq ma mb same hi
    (right.transfer q p hd pq lq lp (q.tree.cover.member mb mark) (by rw [dist_comm];exact e.ends _ hi)) right


theorem oriented_shift {c : Block} (a : Block)
    (eq : (c.place i).pt-(a.place i).pt = a.orient d) :
    dist (a.place i) (c.place i) = N d := by
  rw [dist_comm,Plane.dist_def,eq,a.symmetry.norm]

end Oct.Firm
#print axioms Oct.Firm.match_block
#print axioms Oct.Firm.Fit.local_data
#print axioms Oct.Firm.Fit.ends
#print axioms Oct.Firm.Fit.leaf_left
#print axioms Oct.Firm.Fit.leaf_right
