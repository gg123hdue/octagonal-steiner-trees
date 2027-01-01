import OctProximitySharpPath

/-! The six tip estimates. The first and last hubs use the whole path;
the two inner junctions only have short ordinary terminal rods. -/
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
open Oct.Model

theorem identical_frame (p : Layout s A P) (ma : a ∈ P) (v : Frame a x d f g k)
    (w : Frame a x d' f' g' l) : d=d' ∧ f=f' ∧ g=g' ∧ k=l := by
  obtain ⟨rfl,entry⟩ := v.matching ma p (Set.Subset.refl _) ma w
  rcases entry with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,(v.tipShot ma).unique p (w.tipShot ma) v.geom.ng v.pos w.pos⟩
  exact ((half_lt a.pos).not_ge (((v.railShot ma).unique p (w.tipShot ma) v.geom.nf
    (long_pos a.pos) w.pos).trans_le w.low.2)).elim

theorem end_price (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (mb : b ∈ Q) (v : Frame a x d f g k) (w : Frame b y d f g m)
    (base : Projection x y d f g D) (outer : k=a.scale/2) : |a.scale-b.scale| ≤ 4/3*D := by
  have half := a.pos
  rcases v.point with rfl|rfl|rfl|rfl
  · obtain ⟨rfl,rfl,rfl,_⟩ := identical_frame p ma v (view0 a)
    have rail := direction a J₀ J₁ (-u,u) ((1+r)/4) (by
      ext <;> simp [J₀,J₁,Model.w,u] <;> nlinarith only [r_sq])
    have axis := direction a J₁ J₂ (-(0,-1)) (1/2) (by
      ext <;> simp [J₀,J₁,J₂,Model.w])
    rw [mul_one_div] at axis
    refine price_from_path p q hd pq qp lp lq ma mb v w base
      (d':=a.orient (-(0,-1))) (g':=a.orient (-(u,u))) (l:=a.scale/4)
      ?_ ?_ (g'':=a.orient (u,u)) (l':=a.scale/4) ?_ ?_
    · rw [long,rail,← a.symmetry.neg];exact view1 a
    · rw [long,rail,axis];exact .inr (.inr (.inl rfl))
    · rw [long,rail,axis,← a.symmetry.neg,neg_neg];exact view2 a
    rw [move_dot a.symmetry];simp [dot]
  · have h := (identical_frame p ma v (view1 a)).2.2.2;linarith
  · have h := (identical_frame p ma v (view2 a)).2.2.2;linarith
  obtain ⟨rfl,rfl,rfl,_⟩ := identical_frame p ma v (view3 a)
  have rail := direction a J₃ J₂ (-(-u,u)) ((1+r)/4)
    (by ext <;> simp [J₀,J₁,J₂,J₃,Model.w,u] <;> nlinarith only [r_sq])
  have axis := direction a J₂ J₁ (0,-1) (1/2)
    (by ext <;> simp [J₀,J₁,J₂,Model.w])
  rw [mul_one_div] at axis
  refine price_from_path p q hd pq qp lp lq ma mb v w base
    (d':=a.orient (0,-1)) (g':=a.orient (u,u)) (l:=a.scale/4)
    ?_ ?_ (g'':=a.orient (-(u,u))) (l':=a.scale/4) ?_ ?_
  · rw [long,rail,← a.symmetry.neg,neg_neg];exact view2 a
  · rw [long,rail,axis];exact .inr (.inl rfl)
  · rw [long,rail,axis,← a.symmetry.neg];exact view1 a
  rw [move_dot a.symmetry];simp [dot]

theorem price_loose (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (mb : b ∈ Q) (v : Frame a x d f g k) (w : Frame b y d f g m)
    (base : Projection x y d f g D) :
    |k-m| ≤ 5/6*D ∧
      (go x d (a.scale/2) ∈ a.sites → go y d (b.scale/2) ∈ b.sites ∧
        |a.scale-b.scale| ≤ 4/3*D) := by
  have rate := precise_scale p q hd pq qp lp lq ma mb v w base
  have mark : go x d (a.scale/2) ∈ a.sites ↔ go y d (b.scale/2) ∈ b.sites := by
    exact ⟨axis_same p q hd qp lp lq ma mb v w base.near rate,
      axis_same q p hd pq lq lp mb ma w v (by rw [dist_comm];exact base.near)
        (by rw [abs_sub_comm];exact rate)⟩
  have strong := end_price p q hd pq qp lp lq ma mb v w base
  constructor
  · rw [abs_le]
    rcases v.kind with ⟨t1,u1⟩|⟨t1,u1⟩ <;> rcases w.kind with ⟨t2,u2⟩|⟨t2,u2⟩
    · constructor <;> linarith [abs_le.mp (strong t1)]
    · exact (u2.free (mark.mp u1)).elim
    · exact (u1.free (mark.mpr u2)).elim
    constructor <;> linarith [abs_le.mp rate]
  intro terminal
  refine ⟨mark.mp terminal,strong ?_⟩
  exact (v.kind.resolve_right (fun e => e.2.free terminal)).1

end Oct.Proximity
#print axioms Oct.Proximity.price_loose
