import OctProximityLocal

/-! A fixed-scale local star exists by a perpendicular test on just
three samples. A terminal supports at most two possible rays. -/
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

variable {D m : ℝ} {d' f' g' : V}

def Room (P : List Block) (D : ℝ) := ∀ a ∈ P, 80*D ≤ a.scale

variable {h v w : V} {n : ℝ}

private theorem test_sharp {n : ℕ} (hn : n<8) (hl : 0 < l)
    (t : |(l • compass n-k • compass 0).2| < 2*l/3) :
    compass n = compass 0 ∨ compass n = - compass 0 := by
  have u1 := mul_lt_mul_of_pos_left (show 2/3 < u by unfold u; linarith only [r_lo]) hl
  interval_cases n <;> first | (left;rfl) | (right;ext <;> norm_num [compass];done) |
    (rw [abs_lt] at t; simp [compass] at t; linarith only [t,hl,u1])

theorem line_sharp (i : ∃ j<8, v = compass j) (j : ∃ j<8, w = compass j)
    (hl : 0 < l) (h : N (l • v - k • w) < 2*l/3) : v = w ∨ v = -w := by
  obtain ⟨a,ha,rfl⟩ := i
  obtain ⟨b,hb,rfl⟩ := j
  have m := spin_move b
  have e : spin b (compass b) = compass 0 := by
    rw [spin_compass hb hb,show (b+8-b)%8=0 by omega]
  have near : N (l • compass ((a+8-b)%8) - k • compass 0) < 2*l/3 := by
    rw [← spin_compass hb ha,← e,← m.scalar,← m.scalar,← m.sub,m.norm]
    exact h
  have side := test_sharp (by omega) hl ((snd_le_N _).trans_lt near)
  rw [← spin_compass hb ha,← e,← m.neg] at side
  obtain ⟨_,_,left,_⟩ := m.inverse
  exact side.imp (fun p => left.injective p) (fun p => left.injective p)



theorem line_pair (i : Compass f) (j : Compass g) (hd : 0<D)
    (first : dist (go x f k) (go y g l) ≤ D) (last : dist (go x f m) (go y g n) ≤ D)
    (gap : 3*D < m-k) : f=g ∨ f= -g := by
  have sum := N_add_le ((go x f m).pt-(go y g n).pt) ((go y g l).pt-(go x f k).pt)
  rw [show (go x f m).pt-(go y g n).pt+((go y g l).pt-(go x f k).pt) =
    (m-k) • f - (n-l) • g by simp only [go,sub_smul];abel] at sum
  rw [dist_comm] at first
  rw [Plane.dist_def] at first last
  exact line_sharp i j (by linarith : 0<m-k) (k:=n-l) (by linarith)

theorem anchor (q : Layout t B Q) (hd : 0<D) (pq : Near P Q D) (ma : a ∈ P)
    (big : 80*D ≤ a.scale) (v : Frame a x d f g k) :
    ∃ y, Vertex Q y ∧ dist x y ≤ 8*D := by
  have center : x ∈ ink P := vertex_in (v.axisShot ma).vertex
  obtain ⟨y,hy,near⟩ := pq _ center
  obtain ⟨b,mb,z,w,l',i,u,e,iw,nw,pos,hi,le,rfl⟩ := edge_oriented hy
  have ray : Shot Q z w l' := ⟨_,mb,e⟩
  by_contra! bad
  have low : 7*D < i := by
    linarith [bad z ray.vertex,dist_triangle x (go z w i) z,go_dist z nw hi]
  have high : 7*D < l'-i := by
    have tr := dist_triangle x (go z w i) (go z w l')
    rw [go_gap _ nw,abs_of_nonpos (sub_nonpos.mpr le)] at tr
    linarith [bad _ ray.flip.vertex]
  have stay {f0 : V} (phi : f0=d ∨ f0=f ∨ f0=g) : f0=w ∨ f0= -w := by
    obtain ⟨c,n,j,l0,test⟩ := frame_compass ma v phi
    have rr : 0 < 4*D := by linarith
    obtain ⟨u,hu,distU⟩ := pq _ (on_rail test (by linarith) rr.le (by linarith))
    have short : dist (go z w i) u ≤ 6*D := by
      linarith [dist_triangle (go z w i) x u,dist_triangle x (go x f0 (4*D)) u,
        go_dist x n rr.le,dist_comm x (go z w i),dist_comm x (go x f0 (4*D))]
    have mid := interior q ray nw pos hi le hu (by linarith) (by linarith)
    obtain ⟨a',_,_,rfl⟩ := inside_ray mid pos
    have zero : go x f0 0=x := by simp [go]
    exact line_pair c iw hd (by rw [zero];exact near) distU (by linarith)
  have left := stay (.inl rfl)
  have right := stay (.inr (.inl rfl))
  have sep := v.geom.df
  have miss := v.geom.gap
  grind

theorem ball_safe (p : Layout s A P) (vx : Vertex P x) (limit : Room P D)
    (r : y ∈ ink P) (close : dist x y < 20*D) :
    ∃ a ∈ P, ∃ z, Link a x z ∧ y ∈ Plane.chords.join x z := by
  obtain ⟨e,me,u⟩ := r
  have ends : x=e.1 ∨ x=e.2 := by
    by_cases same : x=y
    · subst y;exact vx.endpoint p me u
    rcases subdivided_gap (live p).least me (fun _ h => positive h) vx same u with i|i|⟨z,m,w⟩
    · exact .inl i
    · exact .inr i
    obtain ⟨b,mb,link⟩ := inc_link m
    linarith [limit _ mb,block_floor link]
  obtain ⟨b,mb,edge⟩ := List.mem_flatMap.mp me
  rcases ends with r|r
  · rw [r];exact ⟨_,mb,e.2,.inl edge,u⟩
  rw [r];exact ⟨_,mb,e.1,.inr edge,reverse u⟩

def Cone (P : List Block) (x : Plane) (f : V) := N f=1 ∧ ∃ i : ℝ, 0 < i ∧ Shot P x f i

theorem sample (q : Layout t B Q) (hd : 0<D) (pq : Near P Q D) (large : Room Q D)
    (ma : a ∈ P) (big : 80*D ≤ a.scale) (v : Frame a x d f g k)
    (vy : Vertex Q y) (close : dist x y ≤ 8*D) {h : V} (pick : h=d ∨ h=f ∨ h=g)
    (pos : 0 ≤ m) (le : m ≤ 10*D) :
    ∃ w : V, Cone Q y w ∧ ∃ j : ℝ, 0≤j ∧ dist (go x h m) (go y w j) ≤ D := by
  obtain ⟨_,n,i,min,edge⟩ := frame_compass ma v pick
  obtain ⟨t,mt,eq⟩ := pq _ (on_rail edge (by linarith) pos (by linarith))
  have small : dist y t < 20*D := by
    linarith [dist_triangle y x t,dist_triangle x (go x h m) t,go_dist x n pos,
      dist_comm y x,dist_comm x (go x h m)]
  obtain ⟨b,mb,z,link,hz⟩ := ball_safe q vy large mt small
  obtain ⟨u,_,nn,e⟩ := compass_link link
  have val := (show 0 < b.scale/4 by linarith [b.pos]).trans_le (block_floor link)
  obtain ⟨j,q',_,h⟩ := inside_ray (e ▸ hz : t ∈ Plane.chords.join y (go y u (dist y z))) val
  rw [h] at eq
  exact ⟨_,⟨nn,_,val,_,mb,by rw [← e];exact link⟩,j,q',eq⟩

end Oct.Proximity
#print axioms Oct.Proximity.anchor
#print axioms Oct.Proximity.sample
