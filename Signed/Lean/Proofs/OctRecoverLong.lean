import OctRecoverMatch

/-! The long diagonal cannot be subdivided. Its two endpoints may not
point ordinary arms at one another: the forced half-scales leave too
little length on the other diagonal. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {d' f' g' : V} {m : ℝ} {c : Block}

theorem fit (_h : Layout s A P) (q : Layout t B Q) (same : ink P = ink Q)
    (p : Frame a x d f g k) (ma : a ∈ P) :
    ∃ b ∈ Q, ∃ m, Frame b x d f g m ∨ Frame b x d g f m := by
  obtain ⟨b,mb,j⟩ := p.transfer ma q same.subset
  obtain ⟨d',f',g',m,w⟩ := j.frame
  obtain ⟨rfl,e⟩ := p.matching ma q same.subset mb w
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,mb,m,.inl w⟩
  exact ⟨_,mb,m,.inr w⟩

theorem face_sum (p : Layout s A P) (q : Layout t B Q) (same : ink P = ink Q)
    (rod : Shot P x f l) (nd : N f = 1) (pos : 0 < l)
    (endHub : Hub P (go x f l)) (ma : a ∈ Q)
    (za : Ordinary a (go x f k)) (tip : (go x f k,x) ∈ a.rods) (hk : 0 < k)
    (mc : c ∈ Q) (zc : Ordinary c (go (go x f l) (-f) m))
    (other : (go (go x f l) (-f) m,go x f l) ∈ c.rods) (hm : 0 < m) :
    l = 2*k ∧ k = a.scale/2 := by
  have first : Shot Q x f k := ⟨_,ma,.inr tip⟩
  have last : Shot Q (go x f l) (-f) m := ⟨_,mc,.inr other⟩
  have far := endHub.transfer q same.subset
  have lt : k < l := by
    apply (first.clip q nd pos far.vertex).lt_of_ne
    rintro rfl
    exact far.not_site q (q.tree.cover.member ma za.mark)
  obtain ⟨e,he,b,mb,w⟩ := rod.resume lt hk nd q same.subset first.flip.vertex
  have ne : a ≠ b := by
    rintro rfl
    have u := only_tip za.mark (.inl tip) w
    have v : go (go x f k) (-f) k = go (go x f k) f e := (go_back ..).trans u
    have kf := (go_unique (by rw [N_neg,nd]) nd hk he v).1
    exact (go_diff x nd hk) (by
      have bad : f = 0 := by ext <;> simp only [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg] at kf <;>
        simp only [Prod.fst_zero,Prod.snd_zero] <;> linarith
      simp [go,bad])
  have tipSite : go x f k ∈ t := q.tree.cover.member ma za.mark
  have hit : go x f k ∈ part b := w.here
  have zb := marks q mb tipSite hit
  obtain ⟨_,newEdge,near⟩ := (edges_at w).resolve_left (fun j => j.free zb)
  have upper : e ≤ l-k := by
    have test : Shot Q (go x f k) f e := ⟨_,mb,w⟩
    exact test.clip q nd (by linarith : 0 < l-k) (by rw [go_add,add_sub_cancel];exact far.vertex)
  have lower : l ≤ k+e := by
    have reach : Hub Q (go (go x f k) f e) := ⟨_,mb,near⟩
    rw [go_add] at reach
    exact rod.clip p nd (add_pos hk he) (reach.transfer p same.symm.subset).vertex
  have step : go (go x f k) f e = go x f l := by rw [go_add,show k+e=l by linarith]
  rw [step] at newEdge
  have back : Shot Q (go x f l) (-f) e := by
    refine ⟨_,mb,.inr ?_⟩
    rw [← step,go_back,step];exact newEdge
  have em := back.unique q last (by rw [N_neg,nd]) he hm
  have fixed : go (go x f l) (-f) m = go x f k := by rw [← em,← step,go_back]
  rw [fixed] at zc other
  have ac : a ≠ c := by
    rintro rfl
    exact go_diff x nd pos (only_tip za.mark (.inl other) (.inl tip))
  have result := opposite_arm q.incidence ma mc ac za zc tip other hk hm
    (show N (-f) = 1 by rw [N_neg,nd])
    (by rw [← neg_sub,go_sub,smul_neg]) (by rw [neg_neg,← em,← step,go_sub])
  exact ⟨by linarith only [upper,lower,em,result.1],result.2.1⟩

theorem split_arms (p : Layout s A P) (q : Layout t B Q) (same : ink P = ink Q)
    (ma : a ∈ P) (mb : b ∈ Q) (j : Frame a x d f g k) (w : Frame b x d g f m) : a.scale/2 ≠ k ∧ b.scale = long a.scale ∧ m=b.scale/2 := by
  obtain ⟨d',g',k',j'⟩ := j.beyond
  obtain ⟨c,mc,e,z⟩ := fit p q same j' ma
  have opposed : long a.scale = 2*m ∧ m=b.scale/2 := by
    rcases z with z|z
    · have eq := (j.railShot ma).flip.hub_eq p q same (z.railShot mc)
        j'.geom.nf (long_pos a.pos) (long_pos c.pos)
        (by rw [go_back];exact ⟨_,ma,j.point⟩) (z.rail_hub mc)
      have back := (z.railShot mc).flip
      rw [← eq,go_back,neg_neg] at back
      have t := (w.tipShot mb).unique q back j.geom.nf w.pos (long_pos a.pos)
      have bad := j.rail_hub ma
      rw [← t] at bad
      exact ((bad.transfer q same.subset).not_site q (q.tree.cover.member mb w.tip.mark)).elim
    exact face_sum p q same (j.railShot ma) j.geom.nf (long_pos a.pos) (j.rail_hub ma) mb
      w.tip w.arm w.pos mc z.tip z.arm z.pos
  have equal : b.scale = long a.scale := by linarith [opposed.1,opposed.2]
  have high := (j.tipShot ma).hub_compare p q same.symm.subset (w.railShot mb) j.geom.ng
    (long_pos b.pos) (w.rail_hub mb)
  rw [equal] at high
  exact ⟨fun e => by linarith only [high,twice_long a.pos,e],equal,opposed.2⟩

end Oct.Recover
#print axioms Oct.Recover.face_sum
#print axioms Oct.Recover.split_arms
