import OctProximitySharpMove

/-! Junction and principal/ordinary directions are intrinsic above 80D. -/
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

structure Projection (x y : Plane) (d f g : V) (D : ℝ) : Prop where
  main : ∃ n : ℝ, N (x.pt-y.pt+n • d) ≤ D
  leg : ∃ n : ℝ, N (x.pt-y.pt+n • f) ≤ D
  short : ∃ n : ℝ, N (x.pt-y.pt+n • g) ≤ D
  near : dist x y ≤ r*D

theorem tripod (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (lp : Room P D) (lq : Room Q D) (ma : a ∈ P)
    (u : Frame a x d f g k) :
    ∃ y, Projection x y d f g D ∧ ∃ b ∈ Q, ∃ m, Frame b y d f g m ∨ Frame b y d g f m := by
  obtain ⟨y,vy,close⟩ := anchor q hd pq ma (lp _ ma) u
  have hit := fun h => line_hit q hd pq lq ma (lp _ ma) u vy close (h:=h)
  have hd0 := hit _ (.inl rfl)
  have hf0 := hit _ (.inr (.inl rfl))
  have hg0 := hit _ (.inr (.inr rfl))
  have near : dist x y ≤ r*D := by
    have off : dot g f=0 := by rw [← u.geom.ortho];unfold dot;ring
    have i := (frame_compass ma u (.inr (.inl rfl))).1
    have j := (frame_compass ma u (.inr (.inr rfl))).1
    exact close_axes x y i j u.geom.ortho (dot_parallel hg0 u.geom.ortho i) (dot_parallel hf0 off j)
  have chooseLine {h : V} (m0 : Parallel Q x y h D) : ∃ v, Cone Q y v ∧ (v=h ∨ v= -h) := by
    rcases m0.1 with o|o
    · exact ⟨_,o,.inl rfl⟩
    exact ⟨_,o,.inr rfl⟩
  obtain ⟨k0,c0,h0⟩ := chooseLine hd0
  obtain ⟨k1,c1,h1⟩ := chooseLine hf0
  obtain ⟨k2,c2,h2⟩ := chooseLine hg0
  have pair : f ≠ -g := by
    intro e
    have test := u.geom.ortho
    rw [e,show dot (-g) g = -dot g g by simp [dot];ring] at test
    have c := compass_euclid (frame_compass ma u (.inr (.inr rfl))).1
    simp only [sqLen,pow_two,dot] at test c
    linarith
  have marked : Hub Q y := by
    have af := u.geom.df
    have ag := u.geom.dg
    have fg := u.geom.fg
    have nf := u.geom.gap
    have ng := u.geom.gap'
    exact c0.joint q c1 c2 (by grind) (by grind) (by grind)
  obtain ⟨b,mb,j⟩ := marked
  obtain ⟨_,_,_,m,w⟩ := j.frame
  obtain ⟨rfl,r⟩ := u.geom.align w.geom
    (fun _ => directed_axis q hd pq ma mb u w near (lp _ ma) (lq _ mb))
  refine ⟨y,⟨hd0.2,hf0.2,hg0.2,near⟩,_,mb,m,?_⟩
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl w
  exact .inr w

end Oct.Proximity
#print axioms Oct.Proximity.tripod
