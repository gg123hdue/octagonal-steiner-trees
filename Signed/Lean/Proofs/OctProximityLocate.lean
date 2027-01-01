import OctProximityScan

/-! Simultaneous orthogonal samples detect a true junction in the other image. -/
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

variable {D : ℝ} {w : V}

theorem dup_tip (q : Layout t B Q) (large : Large Q D)
    (f1 : Tip Q x f D) (f2 : Tip Q x g D) (off : dot f g = 0) (nf : N f=1)
    (ng : N g=1) (ne : f ≠ g) : False := by
  obtain ⟨b,mb,z,y,zs,mem,p,i,hi,eq⟩ := f1
  obtain ⟨c,mc,z',y',zs',mem',p',j,hj,eq'⟩ := f2
  have bound : dist z z' ≤ 242*D := by
    linarith [dist_triangle z x z',dist_comm z x]
  by_cases same : b=c
  · subst c
    have fix : z=z' := by
      by_contra bad
      have lo := b.spacing _ zs _ zs' bad
      linarith [large _ mb,dist_nonneg (x:=z) (y:=z')]
    subst z'
    have u := only_tip zs (.inl mem) (.inl mem')
    exact ne (go_unique nf ng hi hj ((go_eq eq).symm.trans (u.trans (go_eq eq')))).1
  have orth : dot (y.pt-z.pt) (y'.pt-z'.pt) = 0 := by
    rw [eq,eq']
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at off ⊢
    linear_combination (i*j)*off
  have bad := near_perp q.incidence mb mc same zs zs' mem mem' orth
  rcases min_choice b.scale c.scale with u|u <;> rw [u] at bad <;>
    linarith [large _ mb,large _ mc,dist_nonneg (x:=z) (y:=z')]

theorem detect_tip (p : Layout s A P) (ma : a ∈ P) (v : Frame a x d f g k)
    (large : 8192*D < a.scale) (pq : Near P Q D) (qp : Near Q P D) (hd : 0 < D)
    (no : ¬ Loc Q x D) (axis : w=d ∨ w=f ∨ w=g) (bad : ¬ (-w=d ∨ -w=f ∨ -w=g)) :
    Tip Q x w D := by
  obtain ⟨_,n,l,h,m⟩ := frame_compass ma v axis
  obtain ⟨y,hy,b⟩ := pq _ (on_rail m (by linarith) (by linarith : 0≤40*D) (by linarith))
  obtain ⟨c,mc,z,f',len,j,u,e,a',b',c',d',e',rfl⟩ := edge_oriented hy
  exact ordinary_tip p ma v large qp hd no axis bad mc u e a' b' c' d' e' b

theorem locate_hub (p : Layout s A P) (q : Layout t B Q) (ma : a ∈ P)
    (v : Frame a x d f g k) (large : 8192*D < a.scale) (other : Large Q D)
    (pq : Near P Q D) (qp : Near Q P D) (hd : 0 < D) : Loc Q x D := by
  by_contra bad
  have side : f ≠ -g := by
    intro e
    have r := v.geom.ortho
    rw [e,show dot (-g) g = -dot g g by simp [dot];ring] at r
    have u : g ≠ 0 := fun z => by have w := v.geom.ng;rw [z,N_zero] at w;linarith
    have o : dot g g = 0 := by linarith
    have z : g = 0 := by
      simp only [dot] at o
      apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;>
        nlinarith only [o,sq_nonneg g.1,sq_nonneg g.2]
    contradiction
  have fa : ¬ (-f=d ∨ -f=f ∨ -f=g) := by
    have neq : -f ≠ f := by
      intro e
      have q : f=0 := by
        simp only [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg] at e
        ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> linarith
      have u := v.geom.nf;rw [q,N_zero] at u;linarith
    exact fun e => e.elim (Ne.symm v.geom.gap) (fun m => m.elim neq (fun r => side (by rw [← r,neg_neg])))
  have ga : ¬ (-g=d ∨ -g=f ∨ -g=g) := by
    have neq : -g ≠ g := by
      intro e
      have q : g=0 := by
        simp only [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg] at e
        ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> linarith
      have u := v.geom.ng;rw [q,N_zero] at u;linarith
    exact fun e => e.elim (Ne.symm v.geom.gap') (fun m => m.elim (Ne.symm side) neq)
  exact dup_tip q other
    (detect_tip p ma v large pq qp hd bad (.inr (.inl rfl)) fa)
    (detect_tip p ma v large pq qp hd bad (.inr (.inr rfl)) ga)
    v.geom.ortho v.geom.nf v.geom.ng v.geom.fg

end Oct.Proximity
#print axioms Oct.Proximity.locate_hub
