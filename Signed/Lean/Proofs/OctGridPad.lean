import OctGridSlack

/-! Given any assembly supported on a homothetic model lattice, one can
increase its block count arbitrarily, with arbitrarily little displacement
of the terminal set and the drawing. -/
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
variable {i j v w : Grid} {C U : Finset Grid}



structure Padding (s t : Finset Plane) (P Q : List Block) (D : ℝ) : Prop where
  marks : s ⊆ t
  drawing : ink P ⊆ ink Q
  sites : ∀ x ∈ t, ∃ y ∈ s, dist x y ≤ D
  image : Near Q P D

theorem pad_chain (hl : 0 < l) (hd : 0 < D) (n : ℕ)
    (p : Layout (C.image (capPoint l)) A P) (unit : ∀ b ∈ P, b.scale = l) :
    ∃ t B Q, Layout t B Q ∧ Q.length = P.length+(n+1) ∧ Padding (C.image (capPoint l)) t P Q D := by
  have inhabited : C.Nonempty := by
    have h : (C.image (capPoint l)).Nonempty := card_pos.mp (by have := p.size;omega)
    exact image_nonempty.mp h
  obtain ⟨j,mj,ranked⟩ := C.exists_max_image rank inhabited
  let z := capPoint l j
  have tip : z ∈ C.image (capPoint l) := mem_image_of_mem _ mj
  obtain ⟨δ,hδ,sl⟩ := slack (C.image (capPoint l)) z l
  obtain ⟨U,F,plan,len,origin,_,box⟩ := long_chain n
  obtain ⟨k,hk,sub,fee,cost⟩ := tiny_scale hl (lt_min hδ (show 0 < D/5 by linarith)) U origin
  let a := endFrame z k hk
  obtain ⟨B,q,small⟩ := scaled_plan a plan
  have start : z ∈ U.image (framePt a) := mem_image.mpr ⟨_,origin,tip_start z hk⟩
  have distance (x : Plane) (hx : x ∈ U.image (framePt a)) : dist z x ≤ min δ (D/5) := by
    obtain ⟨v,mv,rfl⟩ := mem_image.mp hx
    rw [show dist z (framePt a v) = k*N (vector v) from tip_dist z hk v]
    exact cost _ mv
  have away (x : Plane) (hx : x ∈ C.image (capPoint l)) (ne : x ≠ z)
      (y : Plane) (hy : y ∈ U.image (framePt a)) : l ≤ dist x y := by
    have slackX := sl x hx
    have dy := (distance y hy).trans (min_le_left ..)
    obtain ⟨i,mi,rfl⟩ := mem_image.mp hx
    obtain ⟨v,mv,rfl⟩ := mem_image.mp hy
    have c := box v mv
    apply old_clearance hl hk (ranked _ mi) (fun e => ne (congrArg (capPoint l) e)) c.1 c.2.2.1
    exact slackX.imp_right fun h => (add_le_add_right dy _).trans h
  have enough {A : Assembly.Matrix} {P : List Block} {s : Finset Plane}
      (lay : Layout s A P) : 2 ≤ s.card := by obtain ⟨n,c⟩ := lay.size;omega
  have joint : C.image (capPoint l) ∩ U.image (framePt a) = {z} := by
    ext x
    rw [mem_inter,mem_singleton]
    refine ⟨fun ⟨hx,hy⟩ => ?_,by rintro rfl;exact ⟨tip,start⟩⟩
    by_contra he
    have e := away x hx he x hy
    rw [dist_self] at e
    exact hl.not_ge e
  have d : Divide (C.image (capPoint l) ∪ U.image (framePt a))
      (C.image (capPoint l)) (U.image (framePt a)) z := ⟨rfl,joint,enough p,enough q⟩
  have test : ∀ x ∈ C.image (capPoint l), ∀ y ∈ U.image (framePt a),
      max (A x z) (B z y) ≤ dist x y := by
    intro x hx y hy
    by_cases atTip : x=z
    · subst x
      rw [← p.tracks _ hx _ hx,← q.tracks _ start _ hy,(ultra _).self]
      exact max_le dist_nonneg (under start hy)
    have left := height_bound p hl.le (fun _ m => (unit _ m).le)
    exact (max_le (left ..) ((small ..).trans sub)).trans (away x hx atTip y hy)
  refine ⟨_,_,_,Layout.join d p q test,by simp [len],subset_union_left,?_,?_,?_⟩
  · rw [ink_append];exact Set.subset_union_left
  · intro x hx
    rcases mem_union.mp hx with old|new
    · exact ⟨x,old,by rw [dist_self];exact hd.le⟩
    exact ⟨z,tip,by rw [dist_comm];linarith only [(distance x new).trans (min_le_right ..),hd]⟩
  intro x hx
  rw [ink_append] at hx
  rcases hx with old|new
  · exact ⟨x,old,by rw [dist_self];exact hd.le⟩
  obtain ⟨b,mb,hb⟩ := NearBlocks.ink_cloud.mp new
  have orig := site b (show p₀ ∈ Model.six by simp [Model.six])
  have far := NearBlocks.part_diam hb (sites_part _ orig)
  have touch := distance _ (q.tree.cover.member mb orig)
  have cheap : b.scale = k := by
    obtain ⟨f,mf,rfl⟩ := List.mem_map.mp mb
    have one := plan.packet.2 f mf
    change k*f.scale = k
    rw [one,mul_one]
  rw [cheap] at far
  refine ⟨z,(compact p).2.2.1 tip,?_⟩
  linarith only [far,touch.trans (min_le_right ..),fee.trans (min_le_right ..),
    dist_triangle_right x z (b.place p₀)]

theorem pad_to (hl : 0 < l) (hd : 0 < D) {m : ℕ}
    (p : Layout (C.image (capPoint l)) A P) (unit : ∀ b ∈ P, b.scale = l) (slots : P.length ≤ m) :
    ∃ t B Q, Layout t B Q ∧ Q.length = m ∧ Padding (C.image (capPoint l)) t P Q D := by
  by_cases done : P.length = m
  · exact ⟨_,_,_,p,done,Subset.rfl,Set.Subset.rfl,
      fun x hx => ⟨x,hx,by rw [dist_self];exact hd.le⟩,fun x hx => ⟨x,hx,by rw [dist_self];exact hd.le⟩⟩
  obtain ⟨t,B,Q,q,sz,add⟩ := pad_chain hl hd (m-P.length-1) p unit
  exact ⟨_,_,_,q,by omega,add⟩

end Oct.GridProof
#print axioms Oct.GridProof.pad_to
