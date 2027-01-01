import OctLocalChainAudit

/-! Site coordinates of arbitrary chains in the finite certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Example
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch Oct.LocalBound Oct.GridProof
variable {i j v w : Grid} {C U : Finset Grid}



theorem chain_spine (n : ℕ) :
    ∃ S P, Plan S P ∧ P.length = n+1 ∧ (0,0) ∈ S ∧ ((n:ℤ)+1,2*((n:ℤ)+1)) ∈ S ∧
      ∀ i ∈ S, ∃ m : ℕ, m ≤ n ∧ ∃ v ∈ rect 0 0, i=((m:ℤ),2*(m:ℤ))+v := by
  induction n with
  | zero =>
    refine ⟨_,_,plan_I 0 0,rfl,by simp [rect],by simp [rect],?_⟩
    intro i hi
    exact ⟨0,le_rfl,i,hi,by simp⟩
  | succ n ih =>
    obtain ⟨S,P,p,size,zero,top,box⟩ := ih
    have joint : S ∩ rect ((n:ℤ)+1) (2*((n:ℤ)+1)) = {((n:ℤ)+1,2*((n:ℤ)+1))} := by
      ext i
      rw [mem_inter,mem_singleton]
      refine ⟨fun ⟨hi,m⟩ => ?_,by rintro rfl;exact ⟨top,by simp [rect]⟩⟩
      obtain ⟨m0,b0,w,mw,eq⟩ := box i hi
      simp only [rect,mem_insert,mem_singleton,Prod.ext_iff] at m mw ⊢
      simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add] at eq
      omega
    refine ⟨_,_,p.join (plan_I _ _) joint,by simp [size],mem_union_left _ zero,?_,?_⟩
    · apply mem_union_right
      simp only [rect,mem_insert,mem_singleton,Prod.ext_iff]
      omega
    intro i mi
    rcases mem_union.mp mi with li|ri
    · obtain ⟨m,hm,w,mw,eq⟩ := box i li
      exact ⟨m,by omega,_,mw,eq⟩
    refine ⟨n+1,le_rfl,(i.1-((n:ℤ)+1),i.2-2*((n:ℤ)+1)),?_,?_⟩
    · simp only [rect,mem_insert,mem_singleton,Prod.ext_iff] at ri ⊢
      omega
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add];omega


theorem rect_point (w : Grid) (mw : w ∈ rect 0 0) :
    ∃ j ∈ tips, vector w = (fid j).pt := by
  have p : Switch.pt w ∈ (I 0 0).sites := by rw [I_sites];exact mem_image_of_mem _ mw
  have eq : (I 0 0).place = id := by
    funext y
    apply Plane.ext
    simp [I,Switch.shift,Block.place,vector]
  rw [Block.sites,eq,image_id] at p
  obtain ⟨j,mj,k⟩ := coded_tip _ |>.mp p
  exact ⟨_,mj,congrArg Plane.pt k⟩

theorem head_geometry (w : Grid) (m : ℕ) :
    vector (((m:ℤ),2*(m:ℤ))+w) = vector w + (m:ℝ) • p₅.pt := by
  simp only [vector,p₅,Prod.fst_add,Prod.snd_add,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  module

theorem chain_ray {c : Pose} (ok : c.safe) (m : ℕ) (w : Grid) {j : ℕ}
    (key : vector w = (fid j).pt) :
    (framePt c.realize (((m:ℤ),2*(m:ℤ))+w)).pt =
      coord (c.atN j)+(m:ℝ) • coord (c.atN 5-c.anchor) := by
  have a := congrArg Plane.pt (c.place ok j)
  have b := congrArg Plane.pt (c.place ok 5)
  rw [coord_sub]
  change (c.realize.place (fid j)).pt = coord (c.atN j) at a
  change (c.realize.place (fid 5)).pt = coord (c.atN 5) at b
  rw [← a,← b,show coord c.anchor = c.realize.base by rfl]
  change c.realize.base + c.realize.scale • c.realize.orient (vector (((m:ℤ),2*(m:ℤ))+w)) =
    c.realize.base+c.realize.scale • c.realize.orient (fid j).pt+
      (m:ℝ) • ((c.realize.base+c.realize.scale • c.realize.orient p₅.pt)-c.realize.base)
  rw [head_geometry,key,c.realize.symmetry.add_eq,c.realize.symmetry.scalar]
  change _ = c.realize.base+c.realize.scale • c.realize.orient (fid j).pt+
      (m:ℝ) • ((c.realize.base+c.realize.scale • c.realize.orient p₅.pt)-c.realize.base)
  module

theorem chain_begin (c : Pose) :
    framePt c.realize (0,0) = decode c.anchor := by
  apply Plane.ext
  simp only [framePt,Block.place,Switch.pt,vector,Int.cast_zero,zero_smul,add_zero,c.realize.symmetry.zero_eq,smul_zero]
  rfl

end Oct.Example
#print axioms Oct.Example.chain_ray
#print axioms Oct.Example.chain_spine
