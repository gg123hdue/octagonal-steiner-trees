import OctFillOutlet

/-! Attaching a finite micro-chain, avoiding any assumption of
common orientation or equal scales inside the original assembly. -/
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

theorem outlet_chain (p : Layout s A P) (h : Outlet s) (hd : 0 < D) (n : ℕ) :
    ∃ t B Q, Layout t B Q ∧ Q.length = P.length+(n+1) ∧ Padding s t P Q D := by
  obtain ⟨z,tip,F,mf,contacts⟩ := h
  obtain ⟨δ,hδ,sl⟩ := reserve s z (fun x => level s x z)
  obtain ⟨U,chain,plan,len,origin',_,box⟩ := long_chain n
  obtain ⟨k,hk,sub,fee,cost⟩ := tiny_scale (half_pos hδ) (lt_min (half_pos hδ) (show 0<D/5 by linarith)) U origin'
  let a := sprout z _ mf k hk
  obtain ⟨B,q,small⟩ := scaled_plan a plan
  have start : z ∈ U.image (framePt a) := mem_image.mpr ⟨_,origin',origin z mf hk⟩
  have distance (x : Plane) (hx : x ∈ U.image (framePt a)) : dist z x ≤ min (δ/2) (D/5) := by
    obtain ⟨v,mv,rfl⟩ := mem_image.mp hx
    rw [show dist z (framePt a v) = k*N (vector v) from near_tip z mf hk v]
    exact cost _ mv
  have away (x : Plane) (hx : x ∈ s) (ne : x ≠ z) (y : Plane) (hy : y ∈ U.image (framePt a)) :
      max (A x z) (B z y) ≤ dist x y := by
    obtain ⟨low,price⟩ := sl x hx ne
    have dy := (distance y hy).trans (min_le_left ..)
    obtain ⟨v,mv,rfl⟩ := mem_image.mp hy
    have c := box v mv
    rw [← p.tracks _ hx _ tip]
    apply max_le
    · apply clear mf hk c.1 c.2.2.1 (contacts x hx ne) (under hx tip)
      exact price.imp_right fun e => by linarith only [dy,hδ,e]
    have charge : a.scale ≤ δ/2 := sub
    exact (small ..).trans (charge.trans (by linarith only [low,dy,dist_triangle_right x z (framePt a v)]))
  have enough {A : Assembly.Matrix} {P : List Block} {s : Finset Plane}
      (lay : Layout s A P) : 2 ≤ s.card := by obtain ⟨n,c⟩ := lay.size;omega
  have joint : s ∩ U.image (framePt a) = {z} := by
    ext x
    rw [mem_inter,mem_singleton]
    refine ⟨fun ⟨hx,hy⟩ => ?_,by rintro rfl;exact ⟨tip,start⟩⟩
    by_contra he
    have low := (sl x hx he).1
    have close := (distance x hy).trans (min_le_left ..)
    rw [dist_comm] at close
    linarith only [low,close,hδ]
  have d : Divide (s ∪ U.image (framePt a))
      (s) (U.image (framePt a)) z := ⟨rfl,joint,enough p,enough q⟩
  have test : ∀ x ∈ s, ∀ y ∈ U.image (framePt a),
      max (A x z) (B z y) ≤ dist x y := by
    intro x hx y hy
    by_cases atTip : x=z
    · subst x
      rw [← p.tracks _ hx _ hx,← q.tracks _ start _ hy,(ultra _).self]
      exact max_le dist_nonneg (under start hy)
    exact away x hx atTip y hy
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

theorem fill_to (p : Layout s A P) (h : Outlet s) (hd : 0<D) {m : ℕ} (slots : P.length ≤ m) :
    ∃ t B Q, Layout t B Q ∧ Q.length = m ∧ Padding s t P Q D := by
  by_cases done : P.length = m
  · exact ⟨_,_,_,p,done,Subset.rfl,Set.Subset.rfl,
      fun x hx => ⟨x,hx,by rw [dist_self];exact hd.le⟩,fun x hx => ⟨x,hx,by rw [dist_self];exact hd.le⟩⟩
  obtain ⟨t,B,Q,q,sz,add⟩ := outlet_chain p h hd (m-P.length-1)
  exact ⟨_,_,_,q,by omega,add⟩

end Oct.Fill
#print axioms Oct.Fill.fill_to
