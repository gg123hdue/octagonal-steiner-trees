import OctRecoverLong
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

open Oct.Model
variable {m : ℝ}

theorem Frame.price (p : Layout s A P) (q : Layout t B Q) (same : ink P = ink Q)
    (ma : a ∈ P) (mb : b ∈ Q) (j : Frame a x d f g k) (w : Frame b x d f g m) :
    a.scale = b.scale :=
  long_inj ((j.railShot ma).hub_eq p q same (w.railShot mb) j.geom.nf
    (long_pos a.pos) (long_pos b.pos) (j.rail_hub ma) (w.rail_hub mb))

theorem Frame.shorter (p : Layout s A P) (q : Layout t B Q) (same : ink P = ink Q)
    (ma : a ∈ P) (mb : b ∈ Q) (j : Frame a x d f g k) (w : Frame b x d f g m) :
    k = m := by
  have scale := Frame.price p q same ma mb j w
  rcases j.kind with ⟨l,u⟩|⟨l,u⟩ <;> rcases w.kind with ⟨r,v⟩|⟨r,v⟩
  · rw [l,r,scale]
  · have hit := p.tree.cover.member ma u
    rw [scale] at hit
    exact (((show Hub Q _ from ⟨_,mb,v⟩).transfer p same.symm.subset).not_site p hit).elim
  · have hit := q.tree.cover.member mb v
    rw [← scale] at hit
    exact (((show Hub P _ from ⟨_,ma,u⟩).transfer q same.subset).not_site q hit).elim
  rw [l,r,scale]

theorem Frame.outside (j : Frame a x d f g k) :
    k = a.scale/2 ∨ ∃ d' g', Frame a (go x f (long a.scale)) d' (-f) g' (a.scale/2) := by
  have eq {d' f' g' : V} {k' : ℝ} (v : Frame a x d' f' g' k') : f=f' := by
    rcases v.cover _ j.rail with w|w|w
    · exact False.elim ((half_lt a.pos).ne' (go_unique j.geom.nf v.geom.nd (long_pos a.pos) (half_pos a.pos) w).2)
    · exact (go_unique j.geom.nf v.geom.nf (long_pos a.pos) (long_pos a.pos) w).1
    exact False.elim ((v.low.2.trans_lt (half_lt a.pos)).ne'
      (go_unique j.geom.nf v.geom.ng (long_pos a.pos) v.pos w).2)
  have side {d' f' g' : V} (v : Frame a x d' f' g' (a.scale/2)) : k=a.scale/2 := by
    rcases v.cover _ (show Link a x (go x g k) from .inr j.arm) with z|z|z
    · exact (go_unique j.geom.ng v.geom.nd j.pos (half_pos a.pos) z).2
    · exact False.elim ((j.low.2.trans_lt (half_lt a.pos)).ne (go_unique j.geom.ng v.geom.nf j.pos (long_pos a.pos) z).2)
    exact (go_unique j.geom.ng v.geom.ng j.pos (half_pos a.pos) z).2
  rcases j.point with rfl|rfl|rfl|rfl
  · exact .inl (side (view0 a))
  · right
    rw [eq (view1 a)]
    have key := direction a J₁ J₀ (-(-u,u)) ((1+r)/4) (by
      ext <;> simp [J₀,J₁,Model.w,u] <;> nlinarith only [r_sq])
    rw [long,key,← a.symmetry.neg,neg_neg]
    exact ⟨_,_,view0 a⟩
  · right
    rw [eq (view2 a)]
    have key := direction a J₂ J₃ (-u,u) ((1+r)/4) (by
      ext <;> simp [J₀,J₁,J₂,J₃,Model.w,u] <;> nlinarith only [r_sq])
    rw [long,key,← a.symmetry.neg]
    exact ⟨_,_,view3 a⟩
  exact .inl (side (view3 a))

theorem match_frame (p : Layout s A P) (q : Layout t B Q) (same : ink P = ink Q)
    (ma : a ∈ P) (j : Frame a x d f g k) : ∃ b ∈ Q, Frame b x d f g k ∧ a.scale=b.scale := by
  obtain ⟨b,mb,m,w⟩ := fit p q same j ma
  rcases w with w|w
  · obtain rfl := Frame.shorter p q same ma mb j w
    exact ⟨_,mb,w,Frame.price p q same ma mb j w⟩
  have gap := (split_arms p q same ma mb j w).1
  obtain ⟨e,v,z⟩ := j.outside.resolve_left (Ne.symm gap)
  obtain ⟨c,mc,l,h⟩ := fit p q same z ma
  rcases h with h|h
  · have key := (z.railShot ma).hub_eq p q same (h.railShot mc) z.geom.nf (long_pos a.pos)
      (long_pos c.pos) (z.rail_hub ma) (h.rail_hub mc)
    have back := (h.railShot mc).flip
    rw [← key,go_back,neg_neg] at back
    have val := (w.tipShot mb).unique q back j.geom.nf w.pos (long_pos a.pos)
    have far := (j.rail_hub ma).transfer q same.subset
    rw [← val] at far
    exact (far.not_site q (q.tree.cover.member mb w.tip.mark)).elim
  exact ((split_arms p q same ma mc z h).1 rfl).elim

end Oct.Recover
#print axioms Oct.Recover.match_frame
