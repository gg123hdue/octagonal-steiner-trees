import OctFillCone

/-! A fan of any number of active pairs may land on the same old terminal.
Both the attachment and the shortening case are covered. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Fill
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.GridProof Oct.Proximity Oct.Model Oct.Switch

variable {F : V → V} {C U : Finset Grid} {i j : Grid}


def OldPoint (s : Finset Plane) (A : Assembly.Matrix) (a : Block) (z y : Plane) :=
  ∀ v∈s, v≠z → ∀ w∈a.sites, w≠z →
    max (A v z) a.scale = dist v w → v=y

private theorem high_exit (p : Layout s A P) (d : Divide t s a.sites z)
    (pass : ∀ x∈s, ∀ y∈a.sites, max (A x z) (a.threshold z y) ≤ dist x y)
    (only : OldPoint s A a z y) (G : V→V) (left : Function.LeftInverse G a.orient)
    (right : Function.RightInverse G a.orient)
    (last : a.place p₅≠z) (safe : 0≤ (G ((a.place p₅).pt-y.pt)).2) : Outlet t := by
  have j := Layout.join d p (.one a) pass
  have tip := site a (show p₅ ∈ Model.six by simp [Model.six])
  let w := G ((a.place p₅).pt-y.pt)
  have alone (x : Plane) (hx : x∈t) (miss : x∉a.sites)
      (hit : dist x (a.place p₅)=level t x (a.place p₅)) : x=y := by
    have present := (d.either hx).resolve_right miss
    have nz : x≠z := fun eq => miss (eq.symm ▸ d.both.2)
    apply only _ present nz _ tip last
    rw [hit,j.tracks _ hx _ (d.rc tip)]
    have out : a.place p₅ ∉ s := by
      intro e
      have same : a.place p₅∈s∩a.sites := mem_inter.mpr ⟨e,tip⟩
      rw [d.joint] at same
      exact last (mem_singleton.mp same)
    change max (A x z) a.scale = Assembly.fuse s z A a.threshold x (a.place p₅)
    rw [Assembly.fuse,ite_eq_left present,ite_eq_right out,Block.threshold,ite_eq_right last.symm]
  have pivot' := d.rc tip
  by_cases side : -w.2≤w.1
  · apply wedge pivot' a.symmetry
    intro x hx _ eq
    by_cases here : x∈a.sites
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp here
      obtain ⟨lo,ok⟩ := model_wide (by rwa [check_terminals])
      refine ⟨a.scale • (p₅.pt-i.pt),(a.symmetry.scalar _ _).trans (placed_diff a p₅ i).symm,mul_nonneg a.pos.le lo,?_⟩
      simp only [Prod.smul_snd,Prod.smul_fst,smul_eq_mul,← mul_neg]
      exact mul_le_mul_of_nonneg_left ok a.pos.le
    rw [alone _ hx here eq]
    exact ⟨w,right _,safe,side⟩
  apply wedge pivot' (a.symmetry.comp flipX_move)
  intro x hx _ eq
  by_cases here : x∈a.sites
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp here
    obtain ⟨lo,ok⟩ := base_wide (by rwa [check_terminals])
    let v := a.scale • (p₅.pt-i.pt)
    refine ⟨(-v.1,v.2),?_,mul_nonneg a.pos.le lo,?_⟩
    · change a.orient (- -v.1,v.2)=_
      rw [neg_neg]
      exact (a.symmetry.scalar _ _).trans (placed_diff a _ _).symm
    change -v.2 ≤ -v.1
    simp only [v,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left ok a.pos.le
  rw [alone _ hx here eq]
  refine ⟨(-w.1,w.2),?_,safe,?_⟩
  · change a.orient (- -w.1,w.2)=_
    rw [neg_neg];exact right _
  linarith


private theorem rapid {m : ℕ} (p : Layout s A P) (d : Divide t s a.sites z)
    (pass : ∀ x∈s, ∀ y∈a.sites, max (A x z) (a.threshold z y) ≤ dist x y)
    (only : OldPoint s A a z y) (last : a.place p₅≠z) (slots : (P++[a]).length ≤ m) :
    Approx t (P++[a]) m := by
  obtain ⟨G,mg,iv,right⟩ := a.symmetry.inverse
  have j := Layout.join d p (.one a) pass
  have tip := site a (show p₅ ∈ Model.six by simp [Model.six])
  by_cases hi : 0≤(G ((a.place p₅).pt-y.pt)).2
  · exact approx_of_fill (fillable j slots (.inl (high_exit p d pass only G iv right last hi)))
  by_cases base : a.place p₀=z
  · subst z
    by_cases hit : ∀ x∈s, x≠a.place p₀ → max (A x (a.place p₀)) a.scale < dist x (a.place p₅)
    · apply approx_of_fill (fillable j slots (.inl (host (b:=a) j (by simp) ?_)))
      intro x hx no
      have present := (d.either hx).resolve_right no
      have miss := fun eq : x=a.place p₀ => no (eq.symm ▸ d.both.2)
      have upper := (ultra t).tri x (a.place p₀) (a.place p₅)
      refine lt_of_le_of_lt (upper.trans ?_) (hit _ present miss)
      have old := restrict d.lc present d.both.1
      have last' := restrict d.rc d.both.2 tip
      rw [p.tracks _ present _ d.both.1] at old
      rw [a.level_eq _ d.both.2 _ tip,Block.threshold,ite_eq_right last.symm] at last'
      exact max_le_max old last'
    push Not at hit
    obtain ⟨w,hw,ne,fee⟩ := hit
    have cap := pass _ hw _ tip
    rw [Block.threshold,ite_eq_right last.symm] at cap
    have meet := cap.antisymm fee
    have ex := only _ hw ne _ tip last meet
    subst w
    rw [← d.cover]
    apply open_leaf p d.both.1 (project_test pass) _ slots
    intro x hx away i mi out touch e he gap
    have unique := only _ hx away _ (site a mi) (fun same => out (a.inj same)) touch
    subst x
    let v := G ((a.place i).pt-y.pt)
    have eq : v+a.scale • (p₅.pt-i.pt) = G ((a.place p₅).pt-y.pt) := by
      have bridge := congrArg G (placed_diff a p₅ i)
      rw [mg.scalar,iv] at bridge
      unfold v;rw [← bridge,← mg.add_eq];congr 1;abel
    have price : N v=N (v+a.scale • (p₅.pt-i.pt)) := by
      rw [eq]
      change N (G ((a.place i).pt-y.pt)) = _
      rw [mg.norm,mg.norm,← Plane.dist_def,← Plane.dist_def,dist_comm,dist_comm (a.place p₅),← touch,← meet]
    rw [dist_comm,dist_comm y,Plane.dist_def,Plane.dist_def,shift,sub_right_comm,
      ← mg.norm ((a.place i).pt-y.pt),← mg.norm (((a.place i).pt-y.pt)-e • a.orient i.pt),mg.sub ((a.place i).pt-y.pt) _,mg.scalar,iv]
    exact shared_gain a.pos (by rw [eq];exact lt_of_not_ge hi) price mi out he
  apply approx_of_fill (fillable j slots (.inl ?_))
  have rev : Divide t s a.opposite.sites z := by rw [a.opposite_sites];exact d
  have opp : OldPoint s A a.opposite z y := by unfold OldPoint;rw [a.opposite_sites];exact only
  apply high_exit p rev (by rw [a.opposite_sites];exact pass) opp
    (fun x => -G x) (fun v => by change -G (-a.orient v)=v;rw [mg.neg,iv,neg_neg])
    (fun v => by change -a.orient (-G v)=v;rw [a.symmetry.neg,right,neg_neg])
    (by rw [a.opposite_last];exact base)
  have height : (G ((a.place p₅).pt-(a.place p₀).pt)).2 > 0 := by
    rw [placed_diff,mg.scalar,iv]
    exact mul_pos a.pos (by simp [p₅,p₀,Model.c,Model.b];linarith [r_lo])
  rw [mg.sub] at height hi
  simp only [a.opposite_last,Prod.snd_neg,mg.sub,Prod.snd_sub] at hi height ⊢
  linarith


theorem hub_cut {m : ℕ} (p : Layout s A P) (d : Divide t s a.sites z)
    (pass : ∀ x∈s, ∀ y∈a.sites, max (A x z) (a.threshold z y) ≤ dist x y)
    (sp : OldPoint s A a z y) (slots : (P++[a]).length ≤ m) :
    Approx t (P++[a]) m := by
  by_cases e : a.place p₅=z
  · have flip : Divide t s a.opposite.sites z := by rw [a.opposite_sites];exact d
    have alt := rapid p flip (by rw [a.opposite_sites];exact pass)
      (by unfold OldPoint;rw [a.opposite_sites];exact sp)
      (by rw [a.opposite_last,← e];intro h;have t:=Model.d05;rw [a.inj h,dist_self] at t;linarith [u_pos])
      (show (P++[a.opposite]).length ≤ m by simpa using slots)
    have rev : part a.opposite=part a := Block.trace_eq_of_sites _ _ a.opposite_sites
    unfold Approx at alt ⊢
    rw [ink_append,ink_one,rev] at alt
    rw [ink_append,ink_one]
    exact alt
  exact rapid p d pass sp e slots


theorem centered {m : ℕ} (p : Layout s A P) (base : x∈s)
    (few : ∀ v w, Remote s P v w → v=x ∨ w=x) (slots : P.length≤m) : Approx s P m := by
  rcases choose_leaf p.tree base with ⟨b,e,f⟩|⟨l,a,z,R,d,tree,root,perm⟩
  · exact approx_of_fill (fillable p slots (.inl (f.symm ▸ block_outlet b)))
  have paths := p.incidence.paths.exchange perm
  have single := Branches.one a
  obtain ⟨K,q⟩ := tree.accept (d.routes tree.cover single.cover paths)
  have check (u : Plane) (hu : u∈l) (w : Plane) (hw : w∈a.sites) :
      max (K u z) (a.threshold z w) ≤ dist u w := by
    rw [← q.tracks _ hu _ d.both.1,← a.level_eq _ d.both.2 _ hw]
    exact d.bridge tree.cover single.cover paths _ hu _ hw
  apply Approx.reorder _ perm.symm
  apply hub_cut q d check (y:=x) _ (perm.length_eq.symm.trans_le slots)
  intro v hv vn w hw wn fee
  have out : w∉l := by
    intro ml
    have joint := mem_inter.mpr (show w∈l ∧ w∈a.sites from ⟨ml,hw⟩)
    rw [d.joint] at joint
    exact wn (mem_singleton.mp joint)
  have bad : v∉a.sites := by
    intro mv
    have joint := mem_inter.mpr (show v∈l ∧ v∈a.sites from ⟨hv,mv⟩)
    rw [d.joint] at joint
    exact vn (mem_singleton.mp joint)
  have remote : Remote s P v w := by
    refine ⟨d.lc hv,d.rc hw,?_,?_⟩
    · have j := Layout.join d q (.one a) check
      rw [j.tracks _ (d.lc hv) _ (d.rc hw)]
      change Assembly.fuse l z K a.threshold v w = _
      rw [Assembly.fuse,ite_eq_left hv,ite_eq_right out,Block.threshold,ite_eq_right wn.symm]
      exact fee
    intro c hc cut
    rcases List.mem_append.mp (perm.mem_iff.mp hc) with pre|right
    · exact fun hit => out (tree.cover.member pre hit)
    exact (bad ((List.mem_singleton.mp right) ▸ cut)).elim
  exact (few _ _ remote).resolve_right (fun e => out (e.symm ▸ root))


theorem fan {m : ℕ} (p : Layout s A P) (slots : P.length≤m)
    (common : ∃ x, ∀ v w, Remote s P v w → v=x ∨ w=x) :
    Approx s P m := by
  obtain ⟨x,hub⟩ := common
  by_cases hx : x∈s
  · exact centered p hx hub slots
  apply one_extra p slots
  refine ⟨x,x,?_⟩
  intro v w edge
  exact ((hub v w edge).elim (fun e => hx (e ▸ edge.1)) (fun e => hx (e ▸ edge.2.1))).elim

end Oct.Fill
#print axioms Oct.Fill.hub_cut
#print axioms Oct.Fill.fan
