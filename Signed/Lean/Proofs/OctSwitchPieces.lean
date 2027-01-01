import OctSwitchGrid

/-! The two six-site templates and unit-price attachment at one tip. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace Oct.Switch
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Motion.PlaneLift Finset
open scoped Classical
variable {S U : Finset Grid} {P Q : List Block} {i : Grid}

def rect (x y : ℤ) : Finset Grid :=
  {(x,y),(x+1,y),(x,y+1),(x+1,y+1),(x,y+2),(x+1,y+2)}
def tilt (x y : ℤ) : Finset Grid :=
  {(x,y),(x+1,y),(x-1,y+1),(x,y+1),(x-2,y+2),(x-1,y+2)}

theorem I_sites (x y : ℤ) : (I x y).sites = (rect x y).image pt := by
  have put (i j : ℤ) (z : Plane) (v : z.pt = vector (i,j)) :
      (I x y).place z = pt (x+i,y+j) := by
    apply Plane.ext
    simp only [I,shift,Block.place,id_eq,one_smul,v,pt,vector,Int.cast_add,add_smul]
    abel
  have h0 := put 0 0 Model.p₀ (by simp [Model.p₀,vector])
  have h1 := put 1 0 Model.p₁ (by simp [Model.p₁,vector])
  have h2 := put 0 1 Model.p₂ (by simp [Model.p₂,vector])
  have h3 := put 1 1 Model.p₃ (by simp [Model.p₃,vector,add_comm])
  have h4 := put 0 2 Model.p₄ (by simp [Model.p₄,vector,two_smul])
  have h5 := put 1 2 Model.p₅ (by simp [Model.p₅,vector,two_smul,add_comm])
  simp only [Block.sites,← Model.check_terminals,Model.six,image_insert,image_singleton,
    h0,h1,h2,h3,h4,h5,rect,add_zero]

theorem J_sites (x y : ℤ) : (J x y).sites = (tilt x y).image pt := by
  have put (i j : ℤ) (z : Plane) (v : z.pt = vector (i,j)) :
      (J x y).place z = pt (x+1-i-j,y+j) := by
    apply Plane.ext
    simp only [J,Block.after,Block.place,shift,id_eq,show turn.scale = 1 by rfl,smul_zero,one_smul,mul_one,
      turn.symmetry.zero_eq,add_zero,turn.symmetry.neg,v,pt,vector,
      turn.symmetry.add_eq,turn.symmetry.scalar,turn_b,turn_c,Int.cast_add,Int.cast_sub,Int.cast_one]
    rw [show turn.base = 0 by rfl]
    module
  have h0 := put 0 0 Model.p₀ (by simp [Model.p₀,vector])
  have h1 := put 1 0 Model.p₁ (by simp [Model.p₁,vector])
  have h2 := put 0 1 Model.p₂ (by simp [Model.p₂,vector])
  have h3 := put 1 1 Model.p₃ (by simp [Model.p₃,vector,add_comm])
  have h4 := put 0 2 Model.p₄ (by simp [Model.p₄,vector,two_smul])
  have h5 := put 1 2 Model.p₅ (by simp [Model.p₅,vector,two_smul,add_comm])
  simp only [Block.sites,← Model.check_terminals,Model.six,image_insert,image_singleton,
    h0,h1,h2,h3,h4,h5,tilt,add_zero,sub_zero,add_sub_cancel_right,
    show x+1-2=x-1 by omega]
  ext a;simp;tauto

inductive Plan : Finset Grid → List Block → Prop
  | one {S : Finset Grid} (b : Block) (whereAt : b.sites = S.image pt) (price : b.scale = 1) : Plan S [b]
  | join {S U : Finset Grid} {P Q : List Block} {i : Grid} (a : Plan S P) (b : Plan U Q) (tip : S ∩ U = {i}) : Plan (S ∪ U) (P++Q)

def Packet (S : Finset Grid) (P : List Block) : Prop :=
  (∃ A, Layout (S.image pt) A P) ∧ ∀ b ∈ P, b.scale = 1

theorem plan_I (x y : ℤ) : Plan (rect x y) [I x y] :=
  .one _ (I_sites ..) rfl
theorem plan_J (x y : ℤ) : Plan (tilt x y) [J x y] :=
  .one _ (J_sites ..) (by simp [J,shift,turn,Block.after])

theorem layout_low {s : Finset Plane} {A : Assembly.Matrix} (h : Layout s A P)
    (scales : ∀ b ∈ P, b.scale = 1) : ∀ x y, A x y ≤ 1 := by
  induction h with
  | one b => intro x y; simp [Block.threshold,scales b (by simp)];split <;> norm_num
  | join d l r test il ir =>
    have left := il (fun _ m => scales _ (List.mem_append_left _ m))
    have right := ir (fun _ m => scales _ (List.mem_append_right _ m))
    intro x y
    unfold Assembly.fuse
    split_ifs <;> first | apply left | apply right | exact max_le (left ..) (right ..) | exact max_le (right ..) (left ..)

theorem Packet.levels (h : Packet S P) {x y : Plane}
    (hx : x ∈ S.image pt) (hy : y ∈ S.image pt) :
    level (S.image pt) x y = if x = y then 0 else 1 := by
  obtain ⟨⟨A,lay⟩,scales⟩ := h
  split
  · subst y; exact (ultra _).self _
  rename_i ne
  have low : (fun x y : Plane => if x = y then (0:ℝ) else 1) x y ≤ level (S.image pt) x y := by
    refine maximal (B := fun x y : Plane => if x = y then (0:ℝ) else 1) ?_ ?_ hx hy
    · constructor
      · intro i;simp
      · intro i j;simp [eq_comm]
      · intro i j k;split_ifs <;> norm_num; grind
      intro i j;split <;> norm_num
    · intro i hi j hj
      obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hj
      split
      · exact dist_nonneg
      exact grid_spacing (by intro e;subst v;contradiction)

  exact le_antisymm (by rw [lay.tracks _ hx _ hy];exact layout_low lay scales _ _)
    (by simpa only [ite_eq_right ne] using low)

theorem Packet.join (a : Packet S P) (b : Packet U Q) (atTip : S ∩ U = {i}) :
    Packet (S ∪ U) (P++Q) := by
  obtain ⟨⟨A,l⟩,p⟩ := a
  obtain ⟨⟨B,r⟩,q⟩ := b
  have enough {A : Assembly.Matrix} {P : List Block} {s : Finset Plane}
      (lay : Layout s A P) : 2 ≤ s.card := by obtain ⟨n,c⟩ := lay.size;omega
  have d : Divide ((S ∪ U).image pt) (S.image pt) (U.image pt) (pt i) :=
    ⟨by rw [image_union],by rw [← image_inter _ _ pt_inj,atTip,image_singleton],enough l,enough r⟩
  refine ⟨⟨_,Layout.join d l r ?_⟩,?_⟩
  · intro x hx y hy
    by_cases same : x = y
    · subst y
      have key : x = pt i := mem_singleton.mp (by rw [← d.joint];exact mem_inter.mpr ⟨hx,hy⟩)
      subst x
      rw [← l.tracks _ hx _ hx,← r.tracks _ hy _ hy,(ultra _).self,(ultra _).self,dist_self,max_self]
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    exact (max_le (layout_low l p ..) (layout_low r q ..)).trans
      (grid_spacing (fun e => same (congrArg pt e)))
  intro f hf
  exact (List.mem_append.mp hf).elim (p f) (q f)

theorem Plan.packet (h : Plan S P) : Packet S P := by
  induction h with
  | one b e scale => exact ⟨⟨_,by rw [← e];exact .one _⟩,by simp [scale]⟩
  | join _ _ tip a b => exact a.join b tip

theorem τ_inj : Function.Injective τ := by
  intro i j e
  exact pt_inj (T.inj (by rw [move_pt,move_pt,e]))

theorem move_sites (S : Finset Grid) : (S.image pt).image T.place = (S.image τ).image pt := by
  simp only [image_image,Function.comp_def,move_pt]

theorem Plan.move (h : Plan S P) : Plan (S.image τ) (P.map T.after) := by
  induction h with
  | one b e scale =>
    exact .one _ (by rw [Block.shifted,e,move_sites]) (by simp [T,shift,turn,Block.after,scale])
  | join _ _ tip a b =>
    rw [image_union,List.map_append]
    exact .join a b (by rw [← image_inter _ _ τ_inj,tip,image_singleton])

end Oct.Switch

#print axioms Oct.Switch.I_sites
#print axioms Oct.Switch.J_sites
#print axioms Oct.Switch.Packet.join
