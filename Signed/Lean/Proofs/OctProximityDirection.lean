import OctProximityStar

/-! Unit octagon directions on the assembled edges, and parameters on a rod. -/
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


def Compass (d : V) := ∃ j<8,d=compass j

theorem compass_link (m : Link a x y) : ∃ d, Compass d ∧ N d=1 ∧ y=go x d (dist x y) := by
  have pos : 0 < dist x y := by
    have e := m.member (show a ∈ [a] by simp)
    obtain ⟨j,mj,_,r⟩ := e
    have hp := positive mj
    rcases r with ⟨u,v⟩|⟨u,v⟩
    · rw [u,v] at hp;exact hp
    rw [u,v,dist_comm] at hp;exact hp
  have ok : chord x y = dist x y := by
    rcases m with e|e
    · exact rod_chord a e
    rw [chord_travel.sym,dist_comm];exact rod_chord a e
  obtain ⟨i,h,e⟩ := compass_of_chord (dist_pos.mp pos) ok
  have n := congrArg N e
  rw [N_smul,abs_of_pos pos,N_sub_comm,← Plane.dist_def] at n
  exact ⟨_,⟨i,h,rfl⟩,mul_left_cancel₀ pos.ne' (n.symm.trans (mul_one _).symm),go_eq e⟩

theorem compass_shot (m : Shot P x d l) (nd : N d = 1) (hl : 0 < l) : Compass d := by
  obtain ⟨a,_,v⟩ := m
  obtain ⟨w,i,n,e⟩ := compass_link v
  rw [dist_comm,go_dist x nd hl.le] at e
  exact (go_unique nd n hl hl e).1.symm ▸ i

theorem compass_reverse (m : Shot P x d l) (nd : N d = 1) (hl : 0 < l) : Compass (-d) :=
  compass_shot m.flip (by rw [N_neg,nd]) hl

theorem inside_ray (m : y ∈ Plane.chords.join x (go x d l)) (hl : 0 < l) :
    ∃ j : ℝ, 0 ≤ j ∧ j ≤ l ∧ y = go x d j := by
  obtain ⟨t,⟨a,b⟩,rfl⟩ := m
  refine ⟨t*l,mul_nonneg a hl.le,mul_le_of_le_one_left hl.le b,?_⟩
  apply Plane.ext
  simp only [Plane.segmentMap,go_sub,smul_smul]
  rfl

theorem go_gap (x : Plane) (nd : N d = 1) (k l : ℝ) :
    dist (go x d k) (go x d l) = |k-l| := by
  rw [Plane.dist_def]
  simp only [go,add_sub_add_left_eq_sub,← sub_smul,N_smul,nd,mul_one]

theorem on_rail (m : Shot P x d l) (hl : 0 < l) (hk : 0 ≤ k) (le : k ≤ l) :
    go x d k ∈ ink P := by
  obtain ⟨a,ha,z⟩ := m
  obtain ⟨j,hj,eq,_⟩ := z.member ha
  exact ⟨_,hj,eq ▸ go_join _ _ hl hk le⟩

theorem frame_ray (p : Layout s A P) (ma : a ∈ P) (v : Frame a x d f g k)
    (hit : y ∈ ink P) (close : dist x y < a.scale/4) :
    ∃ w : V, (w=d ∨ w=f ∨ w=g) ∧ ∃ i : ℝ, 0 ≤ i ∧ y=go x w i := by
  rcases frame_ball p ma v hit close with q|q|q
  · obtain ⟨i,w,_,z⟩ := inside_ray q (half_pos a.pos)
    exact ⟨_,.inl rfl,_,w,z⟩
  · obtain ⟨i,w,_,z⟩ := inside_ray q (long_pos a.pos)
    exact ⟨_,.inr (.inl rfl),_,w,z⟩
  obtain ⟨i,w,_,z⟩ := inside_ray q v.pos
  exact ⟨_,.inr (.inr rfl),_,w,z⟩

theorem frame_compass (ma : a ∈ P) (v : Frame a x d f g k) {w : V}
    (pick : w=d ∨ w=f ∨ w=g) : Compass w ∧ N w=1 ∧
      ∃ l, a.scale/4 ≤ l ∧ Shot P x w l := by
  have mk {v : V} {l : ℝ} (h : Shot P x v l) (u : N v = 1) (lv : a.scale/4 ≤ l) :
      Compass v ∧ N v=1 ∧ ∃ i, a.scale/4 ≤ i ∧ Shot P x v i :=
    ⟨compass_shot h u (lt_of_lt_of_le (by linarith [a.pos]) lv),u,l,lv,h⟩
  rcases pick with rfl|rfl|rfl
  · exact mk (v.axisShot ma) v.geom.nd (by linarith [a.pos])
  · exact mk (v.railShot ma) v.geom.nf (by linarith [a.pos,half_lt a.pos])
  exact mk (v.tipShot ma) v.geom.ng v.low.1

theorem edge_oriented (m : y ∈ ink P) :
    ∃ a ∈ P, ∃ x d l k, hub a (go x d l) ∧ Link a x (go x d l) ∧
      Compass d ∧ N d=1 ∧ 0 < l ∧ 0≤k ∧ k≤l ∧ y=go x d k := by
  obtain ⟨e,he,h⟩ := m
  obtain ⟨a,ma,edge⟩ := List.mem_flatMap.mp he
  obtain ⟨d,i,n,u⟩ := compass_link (a:=a) (x:=e.1) (y:=e.2) (.inl edge)
  have pos := positive he
  have joint : hub a e.2 := by
    have v := model_edges edge
    unfold hub;grind
  rw [u] at h
  obtain ⟨k,hk,le,eq⟩ := inside_ray h pos
  exact ⟨_,ma,e.1,d,dist e.1 e.2,k,by rw [← u];exact joint,by rw [← u];exact .inl edge,i,n,pos,hk,le,eq⟩

end Oct.Proximity
#print axioms Oct.Proximity.edge_oriented
#print axioms Oct.Proximity.frame_compass
