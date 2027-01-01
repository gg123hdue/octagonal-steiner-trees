import OctProximityDirection
import OctNearCompass
import OctNearTips

/-! If no junction is close, a long rod meeting an ordinary sample
must point outward and must start at a nearby mark. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Oct.Proximity
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ} {w : V}

def Near (P Q : List Block) (D : ℝ) := ∀ z ∈ ink P, ∃ y ∈ ink Q, dist z y ≤ D

def Large (P : List Block) (D : ℝ) := ∀ a ∈ P, 8192*D < a.scale

def Loc (P : List Block) (x : Plane) (D : ℝ) := ∃ y, Hub P y ∧ dist x y ≤ 128*D

def Tip (P : List Block) (x : Plane) (v : V) (D : ℝ) :=
  ∃ b ∈ P, ∃ z y, z ∈ b.sites ∧ (z,y) ∈ b.rods ∧
    dist x z ≤ 121*D ∧ ∃ e : ℝ, 0 < e ∧ y.pt-z.pt=e • v

theorem gap_go (x y : Plane) (d : V) (k m : ℝ) :
    dist (go x d k) (go y d m) = N ((x.pt-y.pt)+(k-m) • d) := by
  rw [Plane.dist_def];apply congrArg N
  simp only [go,sub_smul];abel

theorem nearby_advance (x y : Plane) (d : V) (k m j : ℝ) :
    dist (go x d (k+j)) (go y d (m+j)) = dist (go x d k) (go y d m) := by
  rw [gap_go,gap_go,add_sub_add_right_eq_sub]

theorem scan (p : Layout s A P) (ma : a ∈ P) (v : Frame a x d f g k)
    (large : 8192*D < a.scale) (close : Near Q P D) (hd : 0 < D)
    (axis : w=d ∨ w=f ∨ w=g)
    {v' : V} (i : Compass v') (nd : N v'=1)
    (n : dist (go x w (40*D)) y ≤ D)
    (hit : go y v' (16*D) ∈ ink Q) : w=v' ∨ w= -v' := by
  obtain ⟨ih,nw,_,_,_⟩ := frame_compass ma v axis
  obtain ⟨t,ht,bound⟩ := close _ hit
  have near : dist (go x w (40*D)) t ≤ 18*D := by
    have z := go_dist y nd (show 0 ≤ 16*D by linarith)
    linarith [dist_triangle (go x w (40*D)) y t,dist_triangle y (go y v' (16*D)) t,
      dist_comm y (go y v' (16*D))]
  obtain ⟨l,len,ray⟩ := (frame_compass ma v axis).2.2
  have inside := interior p ray nw (by linarith) (by linarith : 0 ≤ 40*D) (by linarith) ht
    (by linarith) (by linarith)
  obtain ⟨j,_,_,rfl⟩ := inside_ray inside (by linarith)
  have cone : N ((16*D) • v' - (j-40*D) • w) < 16*D/4 := by
    have add := N_add_le ((go y v' (16*D)).pt-(go x w j).pt) ((go x w (40*D)).pt-y.pt)
    rw [show (go y v' (16*D)).pt-(go x w j).pt+((go x w (40*D)).pt-y.pt) =
      (16*D) • v' - (j-40*D) • w by simp only [go,sub_smul];abel] at add
    rw [Plane.dist_def] at n bound
    linarith only [add,n,bound,hd]
  rcases compass_line i ih (by linarith : 0 < 16*D) cone with rfl|u
  · exact .inl rfl
  exact .inr (by rw [u,neg_neg])

variable {h : V} {m : ℝ}
theorem ordinary_tip (p : Layout s A P) (ma : a ∈ P) (v : Frame a x d f g k)
    (large : 8192*D < a.scale) (close : Near Q P D) (hd : 0 < D) (none : ¬ Loc Q x D)
    (axis : w=d ∨ w=f ∨ w=g) (bad : ¬ (-w=d ∨ -w=f ∨ -w=g))
    (mb : b ∈ Q) (endpt : hub b (go z h l)) (edge : Link b z (go z h l))
    (i : Compass h) (nh : N h=1) (hl : 0 < l) (hu : 0≤m) (le : m≤l)
    (n : dist (go x w (40*D)) (go z h m) ≤ D) : Tip Q x w D := by
  have hw := (frame_compass ma v axis).2.1
  have budget : dist x (go z h m) ≤ 41*D := by
    linarith [dist_triangle x (go x w (40*D)) (go z h m),
      go_dist x hw (show 0 ≤ 40*D by linarith),dist_comm x (go x w (40*D))]
  have far : 128*D < dist x (go z h l) :=
    lt_of_not_ge (fun r => none ⟨_,⟨_,mb,endpt⟩,r⟩)
  have room : 80*D < l-m := by
    have tr := dist_triangle x (go z h m) (go z h l)
    rw [go_gap _ nh,abs_of_nonpos (sub_nonpos.mpr le)] at tr
    linarith
  have ray : Shot Q z h l := ⟨_,mb,edge⟩
  have extra := on_rail ray hl (by linarith : 0 ≤ m+16*D) (by linarith)
  rw [← go_add] at extra
  rcases scan p ma v large close hd axis i nh n extra with orientation|orientation
  · subst h
    have bound : m < 80*D := by
      by_contra! enough
      have test := on_rail ray hl (by linarith : 0 ≤ m+ -(80*D)) (by linarith)
      obtain ⟨t,ht,distT⟩ := close _ test
      have matchPoint : dist (go x (-w) (40*D)) t ≤ 2*D := by
        have j := nearby_advance x z w (40*D) m (-(80*D))
        rw [show 40*D + -(80*D) = -(40*D) by ring,show go x w (-(40*D)) = go x (-w) (40*D) by simp [go]] at j
        linarith [dist_triangle (go x (-w) (40*D)) (go z w (m + -(80*D))) t]
      have base : dist x t < a.scale/4 := by
        have hit := go_dist x (show N (-w)=1 by rw [N_neg,nh]) (show 0 ≤ 40*D by linarith)
        linarith [dist_triangle x (go x (-w) (40*D)) t,dist_comm x (go x (-w) (40*D))]
      obtain ⟨u,a',q,hq,rfl⟩ := frame_ray p ma v ht base
      have e := compass_test (compass_reverse ray nh hl) (frame_compass ma v a').1
        (by linarith : 0 ≤ 40*D) hq (by linarith : 0 ≤ 2*D) matchPoint
        (by rw [dist_self];linarith) (by linarith)
      exact bad (e.symm ▸ a')
    have zz : dist x z ≤ 121*D := by
      linarith [dist_triangle x (go z w m) z,go_dist z nh hu]
    obtain ⟨m1,m2,_⟩ := (edges_at edge).resolve_left (fun q => none ⟨_,⟨_,mb,q⟩,by linarith⟩)
    exact ⟨_,mb,z,_,m1,m2,by linarith,l,hl,go_sub ..⟩
  have test := on_rail ray hl (by linarith : 0 ≤ m+80*D) (by linarith)
  obtain ⟨t,ht,distT⟩ := close _ test
  have matchPoint : dist (go x (-w) (40*D)) t ≤ 2*D := by
    rw [orientation,neg_neg]
    rw [orientation] at n
    have j := nearby_advance x z h (-(40*D)) m (80*D)
    rw [show -(40*D)+80*D=40*D by ring,show go x h (-(40*D))=go x (-h) (40*D) by simp [go]] at j
    linarith [dist_triangle (go x h (40*D)) (go z h (m+80*D)) t]
  have low := go_dist x (show N (-w)=1 by rw [N_neg,hw]) (show 0 ≤ 40*D by linarith)
  obtain ⟨u,a',q,hq,rfl⟩ := frame_ray p ma v ht (by
    linarith [dist_triangle x (go x (-w) (40*D)) t,dist_comm x (go x (-w) (40*D))])
  obtain ⟨_,pm,rs⟩ := (frame_compass ma v axis).2.2
  have e := compass_test (compass_reverse rs hw (by linarith [a.pos]))
    (frame_compass ma v a').1 (by linarith : 0 ≤ 40*D) hq (by linarith : 0 ≤ 2*D) matchPoint
    (by rw [dist_self];linarith) (by linarith)
  exact (bad (e.symm ▸ a')).elim

end Oct.Proximity
#print axioms Oct.Proximity.ordinary_tip
