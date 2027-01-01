import OctProximitySharp

/-! A displacement comparison reaches all four junctions without
changing its two block identities. -/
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

theorem common_step (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (mb : b ∈ Q) (i : Frame a x d f g k) (u : hub b y)
    (hit : dist x y ≤ 4*D) :
    Projection x y d f g D ∧ ∃ m, Frame b y d f g m := by
  obtain ⟨z,close,c,mc,n,w⟩ := precise_fit p q hd pq qp lp lq ma i
  have eql : y=z := by
    obtain ⟨_,_,_,_,t1⟩ := u.frame
    by_contra bad
    linarith [node_bound q mb t1 (w.axisShot mc).vertex bad,lq b mb,close.near,
      mul_lt_mul_of_pos_right r_hi hd,dist_triangle y x z,dist_comm y x]
  subst z
  obtain rfl := u.unique q mb (by obtain ⟨_,_,_,_,v0⟩ := u.frame;exact v0.base) mc w.base
  exact ⟨close,n,w⟩

theorem across_bridge (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (mb : b ∈ Q)
    (i : Frame a x d f g k) (w : Frame b y d f g m) (base : Projection x y d f g D)
    (continuing : hub a (go x d (a.scale/2)))
    (atFar : Frame a (go x d (a.scale/2)) d' f' g' l) :
    Projection (go x d (a.scale/2)) (go y d (b.scale/2)) d' f' g' D ∧
    ∃ n, Frame b (go y d (b.scale/2)) d' f' g' n := by
  have cost := precise_scale p q hd pq qp lp lq ma mb i w base
  have mid : hub b (go y d (b.scale/2)) := by
    rcases w.kind with ⟨_,stop⟩|⟨_,node⟩
    · exact (continuing.free (axis_same q p hd pq lq lp mb ma w i (by rw [dist_comm];exact base.near)
        (by rw [abs_sub_comm];exact cost) stop)).elim
    exact node
  exact common_step p q hd pq qp lp lq ma mb atFar mid
    ((point_bound i.geom.nd hd base.near
      (by rw [abs_le];constructor <;> linarith [abs_le.mp cost])).trans (by linarith))

theorem along_diagonal (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (mb : b ∈ Q)
    (i : Frame a x d f g k) (w : Frame b y d f g m) (base : Projection x y d f g D)
    (opp : Frame a (go x f (long a.scale)) d' f' g' l) :
    Projection (go x f (long a.scale)) (go y f (long b.scale)) d' f' g' D ∧
    ∃ n, Frame b (go y f (long b.scale)) d' f' g' n := by
  obtain ⟨_,_,_,e⟩ := w.beyond
  exact common_step p q hd pq qp lp lq ma mb opp e.point
    ((precise_rail p q hd pq qp lp lq ma mb i w base.near).trans (by linarith [mul_lt_mul_of_pos_right r_hi hd]))

/-- The third matched step supplies the other ordinary support bound. -/
theorem price_from_path (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (mb : b ∈ Q)
    (i : Frame a x d f g k) (w : Frame b y d f g m) (base : Projection x y d f g D)
    (middle : Frame a (go x f (long a.scale)) d' (-f) g' l)
    (cont : hub a (go (go x f (long a.scale)) d' (a.scale/2)))
    {g'' : V} {l' : ℝ}
    (next : Frame a (go (go x f (long a.scale)) d' (a.scale/2)) (-d') f g'' l')
    (slope : dot f d' = u) : |a.scale-b.scale| ≤ (4/3)*D := by
  obtain ⟨pos1,_,ray1⟩ := along_diagonal p q hd pq qp lp lq ma mb i w base middle
  obtain ⟨pos2,_,ray2⟩ := across_bridge p q hd pq qp lp lq ma mb middle ray1 pos1 cont next
  obtain ⟨_,_,_,beyond⟩ := next.beyond
  obtain ⟨pos3,_,ray3⟩ := along_diagonal p q hd pq qp lp lq ma mb next ray2 pos2 beyond
  have left := (frame_compass ma i (.inr (.inl rfl))).1
  have right := (frame_compass ma beyond (.inr (.inl rfl))).1
  have cap : |dot f (x.pt-y.pt)| ≤ D :=
    dot_parallel (show Parallel Q x y g D from ⟨.inl ⟨w.geom.ng,_,w.pos,w.tipShot mb⟩,base.short⟩)
      i.geom.ortho left
  have tail := dot_parallel (show Parallel Q (go (go (go x f (long a.scale)) d' (a.scale/2)) f (long a.scale)) (go (go (go y f (long b.scale)) d' (b.scale/2)) f (long b.scale)) _ D from
    ⟨.inl ⟨ray3.geom.ng,_,ray3.pos,ray3.tipShot mb⟩,pos3.short⟩) beyond.geom.ortho right
  have key (p₀ p₁ : Plane) (v : V) (c d : ℝ) :
      dot f ((go p₀ v c).pt - (go p₁ v d).pt) =
        dot f (p₀.pt-p₁.pt) + (c-d)*dot f v := by
    simp [go,dot];ring
  rw [show dot (-f) = fun i => -dot f i by funext v;simp [dot];ring] at tail
  simp only [abs_neg,key,show dot f f=1 by simpa [dot,sqLen,sq] using compass_euclid left,slope] at tail
  obtain ⟨l1,l2⟩ := abs_le.mp cap
  obtain ⟨h1,h2⟩ := abs_le.mp tail
  unfold long u at h1 h2
  rw [abs_le];constructor
  · by_contra! bad;nlinarith only [bad,r_lo,h1,l2,hd]
  by_contra! bad;nlinarith only [bad,r_lo,h2,l1,hd]

end Oct.Proximity
#print axioms Oct.Proximity.price_from_path
