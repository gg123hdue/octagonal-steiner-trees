import OctProximityPrice
import OctNearAttachment

/-! A directly aligned long edge can encounter a matched terminal only
if its remaining part is another terminal edge. -/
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

variable {D m : ℝ}

theorem block_floor (e : Link a x y) : a.scale/4 ≤ dist x y := by
  have arrow {x y : Plane} (m : (x,y) ∈ a.rods) : a.scale/4 ≤ dist x y := by
    obtain ⟨⟨z,w⟩,h,eq⟩ := List.mem_map.mp m
    change (a.place z,a.place w) = (x,y) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have hit : dist z w ∈ Six.rods.map (fun e => dist e.1 e.2) :=
      List.mem_map.mpr ⟨(z,w),h,rfl⟩
    rw [Model.check_lengths] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rw [a.lengths,div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ a.pos.le
    rcases hit with e|e|e|e|e|e|e|e|e <;> linarith [r_lo]
  rcases e with u|u
  · exact arrow u
  rw [dist_comm];exact arrow u

theorem near_vertex (p : Layout s A P) (vx : Vertex P x) (limit : Safe P D)
    (r : y ∈ ink P) (close : dist x y < 4096*D) :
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

theorem continuation (q : Layout t B Q) (hd : 0 < D) (pq : Near P Q D) (lq : Safe Q D)
    (rod : Shot P x f l) (nd : N f = 1) (base : dist x y ≤ 128*D) (hk : 0 < k)
    (room : k+2100*D ≤ l) (vy : Vertex Q (go y f k)) :
    ∃ c ∈ Q, ∃ j : ℝ, 0 < j ∧ Link c (go y f k) (go (go y f k) f j) := by
  have p : 0 ≤ 2100*D := by linarith
  obtain ⟨z,hz,le⟩ := pq _ (on_rail rod (by linarith) (add_nonneg hk.le p) room)
  have n : dist (go (go y f k) f (2100*D)) z ≤ 129*D := by
    rw [go_add]
    linarith [dist_triangle (go y f (k+2100*D)) (go x f (k+2100*D)) z,
      shift_dist y x f (k+2100*D),dist_comm x y]
  have near : dist (go y f k) z < 4096*D := by
    linarith [go_dist (go y f k) nd p,
      dist_triangle (go y f k) (go (go y f k) f (2100*D)) z,
      dist_comm (go y f k) (go (go y f k) f (2100*D))]
  obtain ⟨c,mc,w,link,t⟩ := near_vertex q vy lq hz near
  obtain ⟨h,di,nh,eq⟩ := compass_link link
  have pos := (show 0 < c.scale/4 by linarith [c.pos]).trans_le (block_floor link)
  obtain ⟨i,hi,_,z'⟩ := inside_ray (eq ▸ t : z ∈ Plane.chords.join (go y f k)
    (go (go y f k) h (dist (go y f k) w))) pos
  have test := compass_test (compass_shot rod nd (by linarith)) di p hi
    (by linarith : 0 ≤ 129*D) (by rw [← z'];exact n)
    (by rw [dist_self];linarith) (by linarith)
  exact ⟨_,mc,_,pos,by rw [← test] at eq;rw [← eq];exact link⟩

theorem facing_room (q : Layout t B Q) (hd : 0 < D) (lq : Safe Q D)
    (ma : a ∈ Q) (j : Frame a x d f g k) (nd : N g=1)
    (base : dist (go x g l) y ≤ 256*D) (vy : Hub Q y)
    (reach : k ≤ l+256*D) : k+2100*D ≤ l := by
  obtain ⟨b,mb,jb⟩ := vy
  obtain ⟨_,_,_,_,w⟩ := jb.frame
  have neq : y ≠ go x g k :=
    fun same => (show Hub Q y from ⟨_,mb,jb⟩).not_site q (same.symm ▸ q.tree.cover.member ma j.tip.mark)
  have min := node_bound q mb w (j.tipShot ma).flip.vertex neq
  by_contra! bad
  have u : |l-k| ≤ 2100*D := by rw [abs_le];constructor <;> linarith
  linarith [lq b mb,go_gap x nd l k,dist_triangle y (go x g l) (go x g k),dist_comm y (go x g l)]

variable {m : ℝ}
theorem continue_tip (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D) (pq : Near P Q D) (qp : Near Q P D)
    (lp : Safe P D) (lq : Safe Q D) (ma : a ∈ P) (mb : b ∈ Q)
    (j : Frame a x d f g k) (w : Frame b y d g f m)
    (base : dist x y ≤ 128*D) (far : Hub Q z) (near : dist (go x f (long a.scale)) z ≤ 128*D) :
    ∃ c ∈ Q, ∃ e, 0 < e ∧ (go y f m,go (go y f m) f e) ∈ c.rods ∧
      go (go y f m) f e = z ∧ m+e ≤ long a.scale + 256*D := by
  have r := edge_barrier q hd (w.tipShot mb) j.geom.nf (by rw [dist_comm];exact base)
    (show 256*D < long a.scale by linarith [lp a ma,half_lt a.pos]) ⟨_,far,near⟩
  have u := facing_room q hd lq mb w j.geom.nf (l:=long a.scale)
    (by linarith [dist_triangle (go y f (long a.scale)) (go x f (long a.scale)) z,
      shift_dist y x f (long a.scale),dist_comm x y]) far r
  obtain ⟨c,mc,e,he,v⟩ := continuation q hd pq lq (j.railShot ma) j.geom.nf base w.pos u
    (w.tipShot mb).flip.vertex
  have mark := q.tree.cover.member mb w.tip.mark
  have sz := marks q mc mark v.here
  obtain ⟨_,tip,hub'⟩ := (edges_at v).resolve_left (fun t => t.free sz)
  have full : Shot Q (go y f m) f e := ⟨_,mc,v⟩
  have reach : Hub Q (go y f (m+e)) := by rw [← go_add];exact ⟨_,mc,hub'⟩
  have lower := edge_barrier p hd (j.railShot ma) j.geom.nf base
    (show 256*D < m+e by linarith [w.low.1,lq _ mb])
    (close_hub reach q p qp pq (lq.large hd) (lp.large hd) hd)
  have upper : m+e ≤ long a.scale+256*D := by
    have vv : Loc Q (go (go x f m) f (long a.scale-m)) D := by
      rw [go_add,add_sub_cancel];exact ⟨_,far,near⟩
    have hi := edge_barrier q hd full j.geom.nf (by rw [shift_dist,dist_comm];exact base)
      (show 256*D < long a.scale-m by linarith) vv
    linarith
  have eq : go (go y f m) f e = z := by
    by_contra ne
    obtain ⟨_,_,_,_,vv⟩ := hub'.frame
    have bar := node_bound q mc vv far.vertex ne
    rw [go_add] at bar
    have dif : dist (go y f (m+e)) (go x f (long a.scale)) ≤ 384*D := by
      have test : |m+e-long a.scale| ≤ 256*D := by rw [abs_le];constructor <;> linarith
      linarith [go_gap y j.geom.nf (m+e) (long a.scale),shift_dist y x f (long a.scale),
        dist_comm y x,dist_triangle (go y f (m+e)) (go y f (long a.scale)) (go x f (long a.scale))]
    linarith [lq _ mc,dist_triangle (go y f (m+e)) (go x f (long a.scale)) z]
  exact ⟨_,mc,_,he,tip,eq,upper⟩

end Oct.Proximity
#print axioms Oct.Proximity.near_vertex
#print axioms Oct.Proximity.continuation
