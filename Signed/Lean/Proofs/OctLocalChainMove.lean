import OctLocalChainAttach

/-! Corresponding chains differ by a single translation. The same argument
also gives the one-block extremizer. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Example
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch Oct.LocalBound Oct.GridProof
variable {i j v w : Grid} {C U : Finset Grid}



variable {R S : List Block}

theorem near_add (h : Near P Q D) (h' : Near R S D) : Near (P++R) (Q++S) D := by
  intro x hx
  rw [ink_append] at hx
  rw [ink_append]
  rcases hx with g|g
  · obtain ⟨y,m,e⟩ := h x g;exact ⟨_,Or.inl m,e⟩
  obtain ⟨y,m,e⟩ := h' x g;exact ⟨_,Or.inr m,e⟩

theorem room_add (a : Room P D) (b : Room Q D) : Room (P++Q) D := by
  intro c mc
  exact (List.mem_append.mp mc).elim (a c) (b c)

theorem moved_part (u w : Block) (shift : V)
    (moved : ∀ x, (u.place x).pt-(w.place x).pt=shift)
    (cost : N shift ≤ D) {x : Plane} (hx : x ∈ part u) :
    ∃ y ∈ part w, dist x y ≤ D := by
  obtain ⟨e,me,hit⟩ := hx
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp me
  obtain ⟨s,ms,rfl⟩ := hit
  refine ⟨Plane.segmentMap (w.place v.1) (w.place v.2) s,?_,?_⟩
  · exact ⟨(w.place v.1,w.place v.2),List.mem_map.mpr ⟨v,mv,rfl⟩,s,ms,rfl⟩
  rw [Plane.dist_def]
  suffices z : (u.place v.1).pt+s • ((u.place v.2).pt-(u.place v.1).pt) -
      ((w.place v.1).pt+s • ((w.place v.2).pt-(w.place v.1).pt)) = shift by
    exact (congrArg N z).le.trans cost
  have eq : (u.place v.2).pt-(u.place v.1).pt=(w.place v.2).pt-(w.place v.1).pt :=
    by rw [sub_eq_iff_eq_add.mp (moved v.2),sub_eq_iff_eq_add.mp (moved v.1),add_sub_add_left_eq_sub]
  rw [eq,add_sub_add_right_eq_sub,moved]

theorem near_chains (P : List Block) (eq : a.orient=b.orient) (sc : a.scale=b.scale)
    (low : N (a.base-b.base) ≤ D) : Near (P.map a.after) (P.map b.after) D := by
  intro x hx
  obtain ⟨e,me,pt⟩ := NearBlocks.ink_cloud.mp hx
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp me
  have tr (z : Plane) : ((a.after u).place z).pt-((b.after u).place z).pt=a.base-b.base := by
    rw [Block.compose,Block.compose]
    simp only [Block.place,eq,sc,add_sub_add_right_eq_sub]
  obtain ⟨y,my,c⟩ := moved_part _ _ _ tr low pt
  exact ⟨_,NearBlocks.ink_cloud.mpr ⟨_,List.mem_map.mpr ⟨_,mu,rfl⟩,my⟩,c⟩

theorem chain_near {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 4) (P : List Block) :
    Near (P.map (child (goalPose n false)).realize.after) (P.map (child (goalPose n true)).realize.after) err ∧
    Near (P.map (child (goalPose n true)).realize.after) (P.map (child (goalPose n false)).realize.after) err := by
  obtain ⟨_,_,gap,e⟩ := chain_data lo hi
  exact ⟨near_chains P e rfl gap,near_chains P e.symm rfl ((dist_comm _ _).le.trans gap)⟩

open Metric

theorem attain_for (p : Layout s A P) (q : Layout t B Q) (lp : Room P err) (lq : Room Q err)
    {m : ℕ} (len : P.length = m) (len' : Q.length = m) (pq : Near P Q err) (qp : Near Q P err)
    (lo : cap (m/2)*err ≤ hausdorffDist (↑s : Set Plane) (↑t : Set Plane)) :
    hausdorffDist (ink P) (ink Q) = err ∧
      hausdorffDist (↑s : Set Plane) (↑t : Set Plane) = cap (m/2)*err := by
  have up : hausdorffDist (ink P) (ink Q) ≤ err :=
    hausdorffDist_le_of_mem_dist err_pos.le pq qp
  have mid := sharp_hausdorff p q len.le len'.le
    (fun _ h => (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 80)).trans (lp _ h))
    (fun _ h => (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 80)).trans (lq _ h))
  have pos : 0 < cap (m/2) := by linarith [one_cap (m/2)]
  have low := le_of_mul_le_mul_left (lo.trans mid) pos
  exact ⟨up.antisymm low,(mid.trans (mul_le_mul_of_nonneg_left up pos.le)).antisymm lo⟩

end Oct.Example
#print axioms Oct.Example.chain_near
#print axioms Oct.Example.attain_for
