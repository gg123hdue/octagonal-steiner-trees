import OctProximityGapSum

/-! The two large matched components facing one another use opposite
ordinary tips. The contact estimate contradicts their total length. -/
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

variable {S D m n : ℝ} {c : Block} {d' g' : V}

theorem no_outer_split (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : D≤S)
    (pq : Near P Q D) (qp : Near Q P D) (survey : Survey P Q D S)
    (ma : a ∈ P) (mb : b ∈ Q) (mc : c ∈ Q)
    (v : Frame a x d f g (a.scale/2)) (u : Frame b y d g f m) (w : Frame c z d' g' (-f) n)
    (pa : Medium a S) (pb : Medium b S) (pc : Medium c S)
    (base : dist x y ≤ 128*S) (close : dist (go x f (long a.scale)) z ≤ 128*S) : False := by
  obtain ⟨near,upper⟩ := gap_sum p q hd ds pq qp survey ma mb mc v u w pa pb pc base close
  have pos := hd.trans_le ds
  have bound : 16*dist (go y f m) (go z (-f) n) < min b.scale c.scale := by
    unfold Medium at pb pc;exact lt_min (by linarith) (by linarith)
  have different : b ≠ c := by
    intro same;subst c
    have eq : go y f m = go z (-f) n := by
      by_contra bad
      linarith [b.spacing _ u.tip.mark _ w.tip.mark bad,show 16384*S < b.scale from pb]
    have e := only_tip u.tip.mark (.inl u.arm) (.inl (eq.symm ▸ w.arm))
    subst z
    have des := (go_unique v.geom.nf w.geom.ng u.pos w.pos eq).1
    have h : f=0 := by
      simp only [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg] at des
      ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> linarith
    have g0 := v.geom.nf;rw [h,N_zero] at g0;linarith
  obtain ⟨cost,ray,nr,db,dc⟩ := near_ordinary q.incidence mb mc different u.tip w.tip u.arm w.arm bound
  have h := congrArg N db
  have i := congrArg N dc
  change dist y (go y f m) = _ at h
  change dist z (go z (-f) n) = _ at i
  rw [dist_comm,go_dist _ v.geom.nf u.pos.le,N_smul,abs_of_pos (half_pos b.pos),nr] at h
  rw [dist_comm,go_dist _ w.geom.ng w.pos.le,N_smul,abs_of_pos (half_pos c.pos),N_neg,nr] at i
  have test := rail_cost p qp hd ds mb u pb base (v.tipShot ma) v.pos
  have maxB : long b.scale < 61/100*b.scale := by unfold long;nlinarith only [r_hi,b.pos]
  have maxA : long a.scale < 61/100*a.scale := by unfold long;nlinarith only [r_hi,a.pos]
  linarith [abs_le.mp cost,show 16384*S < a.scale from pa]

end Oct.Proximity
#print axioms Oct.Proximity.no_outer_split
