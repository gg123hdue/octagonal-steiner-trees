import OctProximitySharpLines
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

variable {D m : ℝ} {d' f' g' h : V}

theorem compass_euclid (e : Compass h) : sqLen h = 1 := by
  obtain ⟨i,hi,rfl⟩ := e
  interval_cases i <;> norm_num [sqLen,compass,u] <;> linarith [r_sq]

theorem dot_parallel (v : Parallel P x y d D) (off : dot f d = 0) (u : Compass f) :
    |dot f (x.pt-y.pt)| ≤ D := by
  obtain ⟨m,h⟩ := v.2
  let w := x.pt-y.pt+m • d
  have r : dot f w = dot f (x.pt-y.pt) := by
    rw [show w=x.pt-y.pt+m • d by rfl,dot_add]
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at off ⊢
    linear_combination m*off
  have test := det_sq f w
  rw [compass_euclid u,r,one_mul] at test
  have b : dot f (x.pt-y.pt)^2 ≤ N w^2 := by linarith [sq_nonneg (det f w),(N_sq_bounds w).1]
  rw [← sq_abs] at b
  exact (le_of_sq_le_sq b (N_nonneg _)).trans h

theorem span_basis (v : V) (ef : Compass f) (eg : Compass g) (off : dot f g=0) :
    v = dot f v • f + dot g v • g := by
  let w := v-(dot f v • f + dot g v • g)
  have orth (x y : V) (ux : sqLen x = 1) (ex : dot x y = 0) :
      dot x (v-(dot x v • x + dot y v • y)) = 0 := by
    simp only [dot,sqLen,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_add,Prod.snd_add] at ex ux ⊢
    linear_combination -(x.1*v.1+x.2*v.2)*ux - (y.1*v.1+y.2*v.2)*ex
  have df : dot f w =0 := orth _ _ (compass_euclid ef) off
  have dg : dot g w =0 := by
    unfold w;rw [add_comm];exact orth _ _ (compass_euclid eg) (by rw [← off];simp [dot];ring)
  have ne : det f g ≠ 0 := by
    intro hv
    have h1 := det_sq f g;rw [hv,off,compass_euclid ef,compass_euclid eg] at h1;norm_num at h1
  have z : w=0 := by
    apply Prod.ext
    · apply mul_left_cancel₀ ne
      simp only [det,dot,Prod.fst_zero,mul_zero] at df dg ⊢
      linear_combination g.2*df-f.2*dg
    apply mul_left_cancel₀ ne
    simp only [det,dot,Prod.snd_zero,mul_zero] at df dg ⊢
    linear_combination f.1*dg-g.1*df
  exact sub_eq_zero.mp z

theorem close_axes (x y : Plane) (ef : Compass f) (eg : Compass g) (off : dot f g=0)
    (f1 : |dot f (x.pt-y.pt)| ≤ D) (g1 : |dot g (x.pt-y.pt)| ≤ D) : dist x y ≤ r*D := by
  rw [Plane.dist_def]
  obtain ⟨i,hi,e⟩ := ef
  have m := spin_move i
  have eq : spin i f = (1,0) := by
    rw [e,spin_compass hi hi,show (i+8-i)%8=0 by omega];rfl
  have one := compass_euclid eg
  have orth := move_dot m f g
  rw [eq,off] at orth
  have len := m.euclidean g
  rw [one] at len
  have ux : (spin i g).1=0 := by simpa [dot] using orth
  have uy : |(spin i g).2|=1 := by
    norm_num [sqLen,ux] at len
    rcases len with v|v <;> rw [v] <;> norm_num
  rw [← m.norm]
  have ur := span_basis (x.pt-y.pt) ⟨_,hi,e⟩ eg off
  have z := congrArg (spin i) ur
  rw [m.add_eq,m.scalar,m.scalar,eq] at z
  rw [z,N_as_max,max_le_iff]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,ux,mul_zero,add_zero,
    zero_add,mul_one,abs_mul,uy]
  constructor <;> unfold q <;> nlinarith [r_lo]

theorem directed_axis (q : Layout t B Q) (hd : 0<D) (pq : Near P Q D)
    (ma : a ∈ P) (mb : b ∈ Q) (j : Frame a x d f g k) (v : Frame b y d' f' g' m)
    (close : dist x y ≤ r*D) (fa : 80*D ≤ a.scale) (fb : 80*D ≤ b.scale)
    (axis : h=d ∨ h=f ∨ h=g) : h=d' ∨ h=f' ∨ h=g' := by
  obtain ⟨iw,nw,l,al,shot⟩ := frame_compass ma j axis
  have pos : 0 ≤ 14*D := by linarith
  obtain ⟨z,mz,near⟩ := pq _ (on_rail shot (by linarith) pos (by linarith))
  obtain ⟨w,o,e,ee,rfl⟩ := frame_ray q mb v mz (by
    linarith [dist_triangle y x z,dist_triangle x (go x h (14*D)) z,go_dist x nw pos,
      dist_comm y x,dist_comm x (go x h (14*D)),mul_lt_mul_of_pos_right r_hi hd])
  have gap : N ((14*D) • h - e • w) < 2*(14*D)/3 := by
    have add := N_add_le ((go x h (14*D)).pt-(go y w e).pt) (y.pt-x.pt)
    rw [show (go x h (14*D)).pt-(go y w e).pt+(y.pt-x.pt) =
      (14*D) • h - e • w by simp only [go];abel, N_sub_comm y.pt x.pt] at add
    rw [Plane.dist_def] at close near
    linarith only [add,near,close,mul_lt_mul_of_pos_right r_hi hd,hd]
  rcases line_sharp iw (frame_compass mb v o).1 (by linarith : 0 < 14*D) gap with e0|e0
  · rw [e0];exact o
  rw [e0,smul_neg,show -((14*D) • w)-e • w= -((14*D) • w + e • w) by abel,
    ← add_smul,N_neg,N_smul,abs_of_nonneg (add_nonneg pos ee),compass_unit (frame_compass mb v o).1] at gap
  linarith

end Oct.Proximity
#print axioms Oct.Proximity.close_axes
#print axioms Oct.Proximity.directed_axis
