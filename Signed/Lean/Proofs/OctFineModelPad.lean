import OctGridEqual

/-! Extension at a maximal-rank end site of any single block. Transport
the clearance inequalities by its unit-scale rigid motion. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.GridProof
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch

variable {C U : Finset Grid}

private theorem one_chain (b : Block) (hd : 0<D) (n : ℕ) :
    ∃ t B Q, Layout t B Q ∧ Q.length = 1+(n+1) ∧ Padding b.sites t [b] Q D := by
  let p := Layout.one b
  let l := b.scale
  have hl : 0 < l := b.pos
  let u : Block := ⟨b.base,1,one_pos,b.orient,b.symmetry⟩
  have transport (x y : Plane) : dist (u.place x) (u.place y) = dist x y := by
    rw [u.lengths];exact one_mul _
  have old : b.sites = ((rect 0 0).image (capPoint l)).image u.place := by
    rw [← cap_marks hl,Block.sites,Block.sites,image_image]
    apply image_congr
    intro v _
    apply Plane.ext
    simp [Function.comp,Block.place,capBlock,u,l,b.symmetry.scalar]
  obtain ⟨j,mj,ranked⟩ := (rect 0 0).exists_max_image rank (show (rect 0 0).Nonempty from ⟨(0,0),by simp [rect]⟩)
  let z := capPoint l j
  let tip0 := u.place z
  have tip : tip0 ∈ b.sites := by
    rw [old];exact mem_image_of_mem _ (mem_image_of_mem _ mj)
  obtain ⟨δ,hδ,sl⟩ := slack ((rect 0 0).image (capPoint l)) z l
  obtain ⟨U,F,plan,len,origin,_,box⟩ := long_chain n
  obtain ⟨k,hk,sub,fee,cost⟩ := tiny_scale hl (lt_min hδ (show 0<D/5 by linarith)) U origin
  let a := u.after (endFrame z k hk)
  obtain ⟨B,q,small⟩ := scaled_plan a plan
  have mapEq (i : Grid) : framePt a i = u.place (framePt (endFrame z k hk) i) := u.compose ..
  have start : tip0 ∈ U.image (framePt a) :=
    mem_image.mpr ⟨_,origin,by rw [mapEq,tip_start]⟩
  have distance (x : Plane) (hx : x ∈ U.image (framePt a)) : dist tip0 x ≤ min δ (D/5) := by
    obtain ⟨v,mv,rfl⟩ := mem_image.mp hx
    unfold tip0
    rw [mapEq,transport,tip_dist]
    exact cost _ mv
  have away (x : Plane) (hx : x ∈ b.sites) (ne : x ≠ tip0)
      (y : Plane) (hy : y ∈ U.image (framePt a)) : l ≤ dist x y := by
    rw [old] at hx
    obtain ⟨x,mx,rfl⟩ := mem_image.mp hx
    have slackX := sl x mx
    have dy := (distance y hy).trans (min_le_left ..)
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mx
    obtain ⟨v,mv,rfl⟩ := mem_image.mp hy
    unfold tip0 at dy
    rw [mapEq,transport] at dy ⊢
    have c := box v mv
    apply old_clearance hl hk (ranked _ mi) (fun e => ne (congrArg (fun a => u.place (capPoint l a)) e)) c.1 c.2.2.1
    exact slackX.imp_right fun h => (add_le_add_right dy _).trans h
  have enough {A : Assembly.Matrix} {P : List Block} {s : Finset Plane}
      (lay : Layout s A P) : 2 ≤ s.card := by obtain ⟨n,c⟩ := lay.size;omega
  have joint : b.sites ∩ U.image (framePt a) = {tip0} := by
    ext x
    rw [mem_inter,mem_singleton]
    refine ⟨fun ⟨hx,hy⟩ => ?_,by rintro rfl;exact ⟨tip,start⟩⟩
    by_contra he
    have e := away x hx he x hy
    rw [dist_self] at e
    exact hl.not_ge e
  have d : Divide (b.sites ∪ U.image (framePt a))
      (b.sites) (U.image (framePt a)) tip0 := ⟨rfl,joint,enough p,enough q⟩
  have test : ∀ x ∈ b.sites, ∀ y ∈ U.image (framePt a),
      max (b.threshold x tip0) (B tip0 y) ≤ dist x y := by
    intro x hx y hy
    by_cases atTip : x=tip0
    · subst x
      rw [← p.tracks _ hx _ hx,← q.tracks _ start _ hy,(ultra _).self]
      exact max_le dist_nonneg (under start hy)
    have left := height_bound p hl.le (by simp [l])
    exact (max_le (left ..) ((small ..).trans (show a.scale ≤ l by change 1*k ≤ l;rw [one_mul];exact sub))).trans (away x hx atTip y hy)
  refine ⟨_,_,_,Layout.join d p q test,by simp [len,add_comm],subset_union_left,?_,?_,?_⟩
  · rw [ink_append];exact Set.subset_union_left
  · intro x hx
    rcases mem_union.mp hx with old|new
    · exact ⟨x,old,by rw [dist_self];exact hd.le⟩
    exact ⟨tip0,tip,by rw [dist_comm];linarith only [(distance x new).trans (min_le_right ..),hd]⟩
  intro x hx
  rw [ink_append] at hx
  rcases hx with old|new
  · exact ⟨x,old,by rw [dist_self];exact hd.le⟩
  obtain ⟨c,mb,hb⟩ := NearBlocks.ink_cloud.mp new
  have orig := site c (show p₀ ∈ Model.six by simp [Model.six])
  have far := NearBlocks.part_diam hb (sites_part _ orig)
  have touch := distance _ (q.tree.cover.member mb orig)
  have cheap : c.scale = k := by
    obtain ⟨f,mf,rfl⟩ := List.mem_map.mp mb
    have one := plan.packet.2 f mf
    change 1*k*f.scale = k
    rw [one,mul_one,one_mul]
  rw [cheap] at far
  refine ⟨tip0,(compact p).2.2.1 tip,?_⟩
  linarith only [far,touch.trans (min_le_right ..),fee.trans (min_le_right ..),
    dist_triangle_right x tip0 (c.place p₀)]


theorem pad_one (b : Block) (hd : 0<D) {m : ℕ} (hm : 1≤m) :
    ∃ t B Q, Layout t B Q ∧ Q.length=m ∧ Padding b.sites t [b] Q D := by
  by_cases one : m=1
  · exact ⟨_,_,_,Layout.one b,one.symm,Subset.rfl,Set.Subset.rfl,
      fun x hx => ⟨x,hx,by rw [dist_self];exact hd.le⟩,fun x hx => ⟨x,hx,by rw [dist_self];exact hd.le⟩⟩
  obtain ⟨t,B,Q,q,sz,add⟩ := one_chain b hd (m-2)
  exact ⟨_,_,_,q,by omega,add⟩

end Oct.GridProof
#print axioms Oct.GridProof.pad_one
