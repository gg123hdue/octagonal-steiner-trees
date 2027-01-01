import OctFirmBasics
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


theorem orientation_pair (ed : b.orient (0,-1) = a.orient (0,-1))
    (eg : b.orient (u,u) = a.orient (u,u)) : b.orient=a.orient := by
  funext v
  have expand : v=(v.1/u) • (u,u)+(v.1-v.2) • ((0,-1):V) := by
    ext <;> simp [div_mul_cancel₀ _ u_pos.ne'] <;> ring
  rw [expand,b.symmetry.add_eq,a.symmetry.add_eq,b.symmetry.scalar,b.symmetry.scalar,
    a.symmetry.scalar,a.symmetry.scalar,ed,eg]

theorem first_pair (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D) (ma : a ∈ P) :
    ∃ b ∈ Q, ∃ c : Block, (c=b ∨ c=b.opposite) ∧ c.orient=a.orient ∧
      |a.scale-c.scale| ≤ 4/3*D ∧ dist (a.place J₀) (c.place J₀) ≤ r*D := by
  obtain ⟨y,base,b,mb,m,j,_,cost,_⟩ := tight_fit p q hd pq qp lp lq ma (view0 a)
  have strong := end_price p q hd pq qp lp lq ma mb (view0 a) j base rfl
  refine ⟨_,mb,?_⟩
  rcases j.point with rfl|rfl|rfl|rfl
  · obtain ⟨d,_,g,_⟩ := identical_frame q mb j (view0 b)
    exact ⟨b,.inl rfl,orientation_pair d.symm g.symm,strong,base.near⟩
  · have step := (identical_frame q mb j (view1 b)).2.2.2
    linarith [abs_le.mp strong,abs_le.mp cost,lp _ ma]
  · have step := (identical_frame q mb j (view2 b)).2.2.2
    linarith [abs_le.mp strong,abs_le.mp cost,lp _ ma]
  obtain ⟨d,_,g,_⟩ := identical_frame q mb j (view3 b)
  rw [b.symmetry.neg] at d g
  exact ⟨b.opposite,.inr rfl,orientation_pair d.symm g.symm,strong,by rw [b.opp_J0];exact base.near⟩

theorem small_jump (hd : 0<D) (orient : b.orient=a.orient)
    (rate : |a.scale-b.scale| ≤ 4/3*D) (near : dist (a.place J₀) (b.place J₀) ≤ r*D)
    (mi : i ∈ nodes) : dist (a.place i) (b.place i) ≤ 4*D := by
  have eq : (a.place i).pt-(b.place i).pt = ((a.place J₀).pt-(b.place J₀).pt) +
      (a.scale-b.scale) • a.orient (i.pt-J₀.pt) := by
    simp only [Block.place,orient,a.symmetry.sub,sub_smul,smul_sub]
    abel
  have size : dist i J₀ ≤ 7/4 := by
    have tr := dist_triangle J₂ J₁ J₀
    rw [dist_comm J₂ J₁,dist_comm J₁ J₀,arm7,arm6] at tr
    have tr' := dist_triangle J₃ J₂ J₀
    rw [dist_comm J₃ J₂,arm8] at tr'
    simp only [nodes,mem_insert,mem_singleton] at mi
    rcases mi with rfl|rfl|rfl|rfl
    · rw [dist_self];norm_num
    · rw [dist_comm,arm6];linarith [r_hi]
    · linarith [r_hi]
    linarith [r_hi]
  rw [Plane.dist_def,eq]
  apply (N_add_le _ _).trans
  rw [N_smul,a.symmetry.norm,← Plane.dist_def i J₀,← Plane.dist_def (a.place J₀) (b.place J₀)]
  linarith [mul_le_mul rate size dist_nonneg (by positivity),mul_lt_mul_of_pos_right r_hi hd]

theorem standard_hub (b : Block) (mi : i ∈ nodes) : hub b (b.place i) := by
  simp only [nodes,mem_insert,mem_singleton] at mi
  rcases mi with rfl|rfl|rfl|rfl <;> simp [hub]

theorem reverse_hub (b : Block) (mi : i ∈ nodes) : hub b (b.opposite.place i) := by
  simp only [nodes,mem_insert,mem_singleton] at mi
  rcases mi with rfl|rfl|rfl|rfl <;> simp [b.opp_J0,b.opp_J1,b.opp_J2,b.opp_J3,hub]

theorem flip_strip (a : Block) (x y : Plane)
    (h : ∃ n : ℝ,N (x.pt-y.pt+n • a.orient (-d)) ≤ D) :
    ∃ n : ℝ,N (x.pt-y.pt+n • a.orient d) ≤ D := by
  obtain ⟨n,h⟩ := h
  exact ⟨-n,by rw [neg_smul,← smul_neg,← a.symmetry.neg];exact h⟩

theorem fit_node {c : Block} (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (mb : b ∈ Q) (v : hub b (c.place i)) (mi : i ∈ nodes)
    (close : dist (a.place i) (c.place i) ≤ 4*D) :
    dist (a.place i) (c.place i) ≤ r*D ∧
      Strip a c i (0,-1) D ∧ Strip a c i (-u,u) D ∧ Strip a c i (u,u) D := by
  simp only [nodes,mem_insert,mem_singleton] at mi
  rcases mi with rfl|rfl|rfl|rfl
  · have c := (common_step p q hd pq qp lp lq ma mb (view0 a) v close).1
    exact ⟨c.near,c.main,c.leg,c.short⟩
  · have c := (common_step p q hd pq qp lp lq ma mb (view1 a) v close).1
    exact ⟨c.near,flip_strip a _ _ c.main,flip_strip a _ _ c.leg,flip_strip a _ _ c.short⟩
  · have c := (common_step p q hd pq qp lp lq ma mb (view2 a) v close).1
    exact ⟨c.near,c.main,c.leg,c.short⟩
  have c := (common_step p q hd pq qp lp lq ma mb (view3 a) v close).1
  exact ⟨c.near,flip_strip a _ _ c.main,flip_strip a _ _ c.leg,flip_strip a _ _ c.short⟩

theorem match_block (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D) (ma : a ∈ P) :
    ∃ b ∈ Q, ∃ c : Block, (c=b ∨ c=b.opposite) ∧ Fit a c D := by
  obtain ⟨b,mb,c,side,o,price,base⟩ := first_pair p q hd pq qp lp lq ma
  refine ⟨b,mb,c,side,o,price,?_⟩
  intro i mi
  refine fit_node p q hd pq qp lp lq ma mb ?_ mi (small_jump hd o price base mi)
  rcases side with rfl|rfl
  · exact standard_hub _ mi
  exact reverse_hub _ mi

end Oct.Firm
#print axioms Oct.Firm.match_block
