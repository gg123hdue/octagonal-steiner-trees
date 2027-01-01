import OctGridLower

/-! Lattice chains of arbitrary lengths in arbitrary similarity frames. -/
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



theorem height_bound (p : Layout s A P) (hd : 0 ≤ D) (cap : ∀ a ∈ P, a.scale ≤ D) :
    ∀ x y, A x y ≤ D := by
  induction p with
  | one a =>
    intro x y
    unfold Block.threshold
    split
    · exact hd
    exact cap a (by simp)
  | join d _ _ _ il ir =>
    have left := il (fun _ m => cap _ (List.mem_append_left _ m))
    have right := ir (fun _ m => cap _ (List.mem_append_right _ m))
    intro x y
    unfold Assembly.fuse
    split_ifs <;> first | apply left | apply right | exact max_le (left ..) (right ..) | exact max_le (right ..) (left ..)

def framePt (a : Block) (i : Grid) := a.place (Switch.pt i)

theorem frame_inj (a : Block) : Function.Injective (framePt a) := a.inj.comp pt_inj

theorem scaled_plan (a : Block) (h : Plan C P) :
    ∃ A, Layout (C.image (framePt a)) A (P.map a.after) ∧ ∀ x y, A x y ≤ a.scale := by
  induction h with
  | @one S b e sc =>
    have w : (a.after b).sites = S.image (framePt a) := by
      rw [Block.shifted,e,image_image];rfl
    refine ⟨_,by rw [← w];exact Layout.one _,?_⟩
    exact height_bound (.one (a.after b)) a.pos.le (by simp [Block.after,sc])
  | @join S U L R t l r tip il ir =>
    obtain ⟨A,p,hp⟩ := il
    obtain ⟨B,q,hq⟩ := ir
    have enough {A : Assembly.Matrix} {P : List Block} {s : Finset Plane}
        (lay : Layout s A P) : 2 ≤ s.card := by obtain ⟨n,c⟩ := lay.size;omega
    have d : Divide ((S ∪ U).image (framePt a)) (S.image (framePt a)) (U.image (framePt a)) (framePt a t) :=
      ⟨by rw [image_union],by rw [← image_inter _ _ (frame_inj a),tip,image_singleton],enough p,enough q⟩
    rw [List.map_append]
    refine ⟨_,Layout.join d p q ?_,?_⟩
    · intro x hx y hy
      by_cases same : x=y
      · subst y
        have eq : x = framePt a t := mem_singleton.mp (by rw [← d.joint];exact mem_inter.mpr ⟨hx,hy⟩)
        subst x
        rw [← p.tracks _ hx _ hx,← q.tracks _ hy _ hy,(ultra _).self,(ultra _).self,dist_self,max_self]
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      obtain ⟨w,_,rfl⟩ := mem_image.mp hy
      unfold framePt
      rw [a.lengths]
      exact (max_le (hp ..) (hq ..)).trans (le_mul_of_one_le_right a.pos.le
        (grid_spacing (fun e => same (congrArg (framePt a) e))))
    intro x y
    unfold Assembly.fuse
    split_ifs <;> first | apply hp | apply hq | exact max_le (hp ..) (hq ..) | exact max_le (hq ..) (hp ..)

theorem long_chain (n : ℕ) :
    ∃ S P, Plan S P ∧ P.length = n+1 ∧ (0,0) ∈ S ∧ ((n:ℤ)+1,2*((n:ℤ)+1)) ∈ S ∧
      ∀ i ∈ S, 0 ≤ i.1 ∧ i.1 ≤ n+1 ∧ 0 ≤ i.2 ∧ i.2 ≤ 2*((n:ℤ)+1) := by
  induction n with
  | zero =>
    refine ⟨_,_,plan_I 0 0,rfl,by simp [rect],by simp [rect],?_⟩
    intro i hi
    simp only [rect,mem_insert,mem_singleton,Prod.ext_iff] at hi
    omega
  | succ n ih =>
    obtain ⟨S,P,p,size,zero,top,box⟩ := ih
    have joint : S ∩ rect ((n:ℤ)+1) (2*((n:ℤ)+1)) = {((n:ℤ)+1,2*((n:ℤ)+1))} := by
      ext i
      rw [mem_inter,mem_singleton]
      refine ⟨fun ⟨hi,m⟩ => ?_,by rintro rfl;exact ⟨top,by simp [rect]⟩⟩
      have w := box i hi
      simp only [rect,mem_insert,mem_singleton,Prod.ext_iff] at m ⊢
      omega
    refine ⟨_,_,p.join (plan_I _ _) joint,by simp [size],mem_union_left _ zero,?_,?_⟩
    · apply mem_union_right
      simp only [rect,mem_insert,mem_singleton,Prod.ext_iff]
      omega
    intro i mi
    rcases mem_union.mp mi with li|ri
    · have w := box i li;omega
    simp only [rect,mem_insert,mem_singleton,Prod.ext_iff] at ri
    omega

end Oct.GridProof
#print axioms Oct.GridProof.long_chain
#print axioms Oct.GridProof.scaled_plan
