import OctRecoverFrame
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
variable {d' f' g' : V} {m : ℝ}

theorem Frame.germs (p : Frame a x d f g k) (ma : a ∈ P) (inc : ink P ⊆ ink Q) :
    Seen Q x d ∧ Seen Q x f ∧ Seen Q x g :=
  ⟨(p.axisShot ma).transport (half_pos a.pos) p.geom.nd inc,
    (p.railShot ma).transport (long_pos a.pos) p.geom.nf inc,
    (p.tipShot ma).transport p.pos p.geom.ng inc⟩

theorem Frame.transfer (p : Frame a x d f g k) (ma : a ∈ P) (q : Layout t B Q)
    (inc : ink P ⊆ ink Q) : Hub Q x := by
  have v := p.geom
  obtain ⟨e,l,r⟩ := p.germs ma inc
  exact hub_of_three q v.nd v.nf v.ng v.df v.dg v.fg v.gap e l r

theorem Hub.transfer (p : Hub P x) (q : Layout t B Q) (inc : ink P ⊆ ink Q) : Hub Q x := by
  obtain ⟨a,ma,ja⟩ := p
  obtain ⟨_,_,_,_,h⟩ := ja.frame
  exact h.transfer ma q inc

theorem Hub.vertex (p : Hub P x) : Vertex P x := by
  obtain ⟨a,ma,ja⟩ := p
  obtain ⟨_,_,_,_,h⟩ := ja.frame
  exact (h.axisShot ma).vertex

theorem Hub.not_site (p : Hub P x) (h : Layout s A P) : x ∉ s := by
  obtain ⟨a,ma,ja⟩ := p
  obtain ⟨_,_,_,_,e⟩ := ja.frame
  exact fun m => ja.free (marks h ma m e.base)

theorem Frame.matching (p : Frame a x d f g k) (ma : a ∈ P) (q : Layout t B Q)
    (inc : ink P ⊆ ink Q) (mb : b ∈ Q) (w : Frame b x d' f' g' m) :
    d=d' ∧ ((f=f' ∧ g=g') ∨ (f=g' ∧ g=f')) := by
  obtain ⟨e,u,v⟩ := p.germs ma inc
  apply p.geom.align w.geom
  intro z hz
  have n : N z = 1 := by rcases hz with rfl|rfl|rfl; exact p.geom.nd;exact p.geom.nf;exact p.geom.ng
  have s : Seen Q x z := by rcases hz with rfl|rfl|rfl <;> assumption
  obtain ⟨l,hl,c,hc,link⟩ := s.shot q (p.transfer ma q inc).vertex n
  obtain rfl := w.point.unique q mb w.base hc link.here
  rcases w.cover _ link with e|e|e
  · exact .inl (go_unique n w.geom.nd hl (half_pos b.pos) e).1
  · exact .inr (.inl (go_unique n w.geom.nf hl (long_pos b.pos) e).1)
  exact .inr (.inr (go_unique n w.geom.ng hl w.pos e).1)

theorem Shot.hub_compare (p : Layout s A P) (_q : Layout t B Q) (inc : ink Q ⊆ ink P)
    (m : Shot P x d l) (_n : Shot Q x d k) (nd : N d = 1) (hk : 0 < k)
    (j : Hub Q (go x d k)) : l ≤ k :=
  m.clip p nd hk (j.transfer p inc).vertex

theorem Shot.hub_eq (p : Layout s A P) (q : Layout t B Q) (h : ink P = ink Q)
    (m : Shot P x d l) (n : Shot Q x d k) (nd : N d = 1) (hl : 0 < l) (hk : 0 < k)
    (i : Hub P (go x d l)) (j : Hub Q (go x d k)) : l=k :=
  le_antisymm (m.hub_compare p q h.symm.subset n nd hk j)
    (n.hub_compare q p h.subset m nd hl i)

theorem Frame.rail_hub (p : Frame a x d f g k) (ma : a ∈ P) :
    Hub P (go x f (long a.scale)) := by
  obtain ⟨_,_,_,w⟩ := p.beyond
  exact ⟨_,ma,w.point⟩

theorem go_add (x : Plane) (d : V) (k m : ℝ) : go (go x d k) d m = go x d (k+m) := by
  apply Plane.ext;simp [go,add_smul,add_assoc]

theorem Shot.resume (p : Shot P x d l) (lt : k < l) (hk : 0 < k)
    (nd : N d = 1) (q : Layout t B Q) (inc : ink P ⊆ ink Q) (v : Vertex Q (go x d k)) :
    ∃ j, 0 < j ∧ Shot Q (go x d k) d j := by
  have z : 0 < l-k := sub_pos.mpr lt
  have m : Seen Q (go x d k) d := by
    obtain ⟨a,ha,e⟩ := p
    obtain ⟨u,hu,eq,_⟩ := e.member ha
    let F := (Images.rods Q).toFinset.filter (fun j => go x d k ∉ Plane.chords.join j.1 j.2)
    let U := ⋃ j ∈ F, Plane.chords.join j.1 j.2
    have closed : IsClosed U := isClosed_biUnion_finset (fun _ _ => (Plane.chords.compact _ _).isClosed)
    have hx : go x d k ∈ Uᶜ := by
      intro hit
      obtain ⟨j,hj,t⟩ := Set.mem_iUnion₂.mp hit
      exact (mem_filter.mp hj).2 t
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp closed.isOpen_compl _ hx
    let m := min (l-k) (r/2)
    have hm : 0 < m := lt_min z (by linarith)
    have mem : go (go x d k) d m ∈ ink P := by
      rw [go_add]
      exact ⟨_,hu,by rw [← eq];exact go_join _ _ (hk.trans lt) (add_pos hk hm).le (by have := min_le_left (l-k) (r/2);unfold m;linarith)⟩
    obtain ⟨i,hi,w⟩ := inc mem
    refine ⟨i,hi,?_,m,hm,w⟩
    by_contra n
    have g : go (go x d k) d m ∈ Metric.ball (go x d k) r := by
      rw [Metric.mem_ball,go_dist _ nd hm.le];exact (min_le_right _ _).trans_lt (by linarith)
    exact sub g (Set.mem_iUnion₂.mpr ⟨i,mem_filter.mpr ⟨List.mem_toFinset.mpr hi,n⟩,w⟩)
  exact m.shot q v nd

end Oct.Recover
#print axioms Oct.Recover.Frame.matching
#print axioms Oct.Recover.Shot.resume
