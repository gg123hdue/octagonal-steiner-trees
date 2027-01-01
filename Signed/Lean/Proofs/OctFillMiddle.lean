import OctFillCross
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


private theorem contacts (middleA : middle a z) :
    a.Contact z (a.orient Model.c) ∧ a.Contact z (a.orient (-Model.c)) := by
  have unit : N Model.c=1 := by simpa [Plane.dist_def,p₀,p₂] using Model.d02
  constructor
  · refine ⟨(a.symmetry.norm _).trans unit,?_⟩
    rcases middleA with rfl|rfl
    · exact ⟨_,site a (show p₄ ∈ Model.six by simp [Model.six]),by rw [placed_diff];simp [p₄,p₂]⟩
    exact ⟨_,site a (show p₅ ∈ Model.six by simp [Model.six]),by rw [placed_diff];simp [p₅,p₃]⟩
  refine ⟨(a.symmetry.norm _).trans (by simp [unit]),?_⟩
  rcases middleA with rfl|rfl
  · exact ⟨_,site a (show p₀ ∈ Model.six by simp [Model.six]),by rw [placed_diff];simp [p₀,p₂]⟩
  exact ⟨_,site a (show p₁ ∈ Model.six by simp [Model.six]),by rw [placed_diff];simp [p₁,p₃]⟩

theorem overhang (h : Incidence s P) (ha : a∈P) (hb : b∈P) (ne : a ≠ b)
    (za : z∈a.sites) (zb : z∈b.sites) (ma : middle a z) (mb : middle b z) (sz : a.scale ≤ b.scale)
    (hf : Move F) (east : ∀ v, |(F (a.orient v)).1|=|v.1|) :
    ∃ x ∈ b.sites, (1+r)/4 * a.scale ≤ (F x.pt).1-(F z.pt).1 := by
  obtain ⟨ac,_⟩ := contacts ma
  obtain ⟨bc,bn⟩ := contacts mb
  have sep := h.contact_separation ha hb ne za zb ac bc
  have sep' := h.contact_separation ha hb ne za zb ac bn
  obtain ⟨G,mg,iv,right⟩ := a.symmetry.inverse
  rw [← mg.norm,mg.sub,iv] at sep sep'
  rw [b.symmetry.neg,mg.neg,sub_neg_eq_add] at sep'
  have d := crossed (mg.comp b.symmetry) sep sep'
  have big : (1+r)/4 * a.scale ≤ (1+r)/4 * b.scale :=
    mul_le_mul_of_nonneg_left sz (by linarith [r_lo])
  have same : |(G (b.orient Model.c)).1|=|(F (b.orient Model.c)).1| := by
    exact (east (G (b.orient Model.c))).symm.trans (by rw [right (b.orient Model.c)])
  rw [same,le_abs] at d
  obtain ⟨_,x,hx,eq⟩ := bc
  obtain ⟨_,y,hy,ey⟩ := bn
  rcases d with l|l
  · refine ⟨x,hx,?_⟩
    have t := congrArg F eq
    rw [hf.sub,hf.scalar] at t
    have v := congrArg Prod.fst t
    rw [Prod.fst_sub,Prod.smul_fst,smul_eq_mul] at v
    linarith only [v,big,mul_le_mul_of_nonneg_left l b.pos.le]
  refine ⟨y,hy,?_⟩
  have t := congrArg F ey
  rw [hf.sub,hf.scalar,b.symmetry.neg,hf.neg] at t
  have v := congrArg Prod.fst t
  rw [Prod.fst_sub,Prod.smul_fst,smul_eq_mul,Prod.fst_neg] at v
  linarith only [v,big,mul_le_mul_of_nonneg_left l b.pos.le]

private theorem primary (hf : Move F) (loss : (F (a.place p₀).pt).1 < (F (a.place p₄).pt).1)
    (win : (F (a.place p₅).pt).1 < (F (a.place p₄).pt).1) :
    ∀ v, (F (a.orient v)).1 = -v.1 := by
  have dx {x y : Plane} (h : (F (a.place x).pt).1 < (F (a.place y).pt).1) :
      (F (a.orient (x.pt-y.pt))).1 < 0 := by
    have r := sub_neg.mpr h
    rw [← Prod.fst_sub,← hf.sub,placed_diff,hf.scalar,Prod.smul_fst,smul_eq_mul] at r
    exact neg_of_mul_neg_right r a.pos.le
  have bc := dx loss
  have bb := dx win
  simp only [p₀,p₄,p₅,zero_sub,add_sub_cancel_left,a.symmetry.neg,hf.neg,
    a.symmetry.add_eq,hf.add_eq,Prod.fst_neg,Prod.fst_add] at bc bb
  have w := cross_axis (neg_move.comp (hf.comp a.symmetry))
    (by change -(F (a.orient Model.c)).1 < 0;linarith only [bc])
    (by change 0 < -(F (a.orient Model.b)).1;linarith only [bb])
  intro v
  have e : -(F (a.orient v)).1 = v.1 := w v
  linarith only [e]

private theorem mirror_primary (hf : Move F) (loss : (F (a.place p₅).pt).1 < (F (a.place p₁).pt).1)
    (win : (F (a.place p₀).pt).1 < (F (a.place p₁).pt).1) :
    ∀ v, (F (a.orient v)).1 = v.1 := by
  have dx {x y : Plane} (h : (F (a.place x).pt).1 < (F (a.place y).pt).1) :
      (F (a.orient (x.pt-y.pt))).1 < 0 := by
    have r := sub_neg.mpr h
    rw [← Prod.fst_sub,← hf.sub,placed_diff,hf.scalar,Prod.smul_fst,smul_eq_mul] at r
    exact neg_of_mul_neg_right r a.pos.le
  have bc := dx loss
  have bb := dx win
  simp only [p₀,p₁,p₅,zero_sub,add_sub_cancel_right,a.symmetry.neg,hf.neg,
    a.symmetry.add_eq,hf.add_eq,Prod.fst_neg,Prod.fst_add] at bc bb
  exact cross_axis (hf.comp a.symmetry) (by linarith only [bc])
    (by linarith only [bb])


theorem drop_tip (h : Incidence s P) (ha : a∈P) (hb : b∈P) (ne : a ≠ b)
    (za : z∈a.sites) (zb : z∈b.sites) (ma : middle a z) (mb : middle b z) (sz : a.scale ≤ b.scale) :
    ∃ u ∈ corners a, ∀ F, Move F → reach F ((corners a).erase u ∪ corners b) u := by
  have use (w : Plane) (hw : w ∈ b.sites) (F : V → V) (hf : Move F) (u : Plane)
      (ok : (F u.pt).1 ≤ (F w.pt).1) : reach F ((corners a).erase u ∪ corners b) u := by
    obtain ⟨v,mv,hi⟩ := cover_corners hf hw
    exact ⟨v,mem_union_right _ mv,ok.trans hi⟩
  have keep {u v : Plane} (hv : v∈corners a) (ne : v ≠ u) :
      v ∈ (corners a).erase u ∪ corners b := mem_union_left _ (mem_erase.mpr ⟨ne,hv⟩)
  have zero : a.place p₀ ∈ corners a := by simp [corners]
  have five : a.place p₅ ∈ corners a := by simp [corners]
  have test (v w : Plane) (ok : (v=p₀ ∧ w=p₄) ∨ (v=p₅ ∧ w=p₄) ∨
      (v=p₀ ∧ w=p₁) ∨ (v=p₅ ∧ w=p₁)) : a.place v ≠ a.place w := by
    intro e
    have same := congrArg (fun i : Plane => i.pt.2) (a.inj e)
    rcases ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [p₀,p₁,p₄,p₅,Model.b,Model.c] at same <;> linarith only [same,r_lo,r_hi]
  rcases ma with eq|eq
  · refine ⟨a.place p₄,by simp [corners],?_⟩
    intro F hf
    rcases le_or_gt (F (a.place p₄).pt).1 (F (a.place p₀).pt).1 with one|one
    · exact ⟨_,keep zero (test _ _ (.inl ⟨rfl,rfl⟩)),one⟩
    rcases le_or_gt (F (a.place p₄).pt).1 (F (a.place p₅).pt).1 with two|two
    · exact ⟨_,keep five (test _ _ (.inr (.inl ⟨rfl,rfl⟩))),two⟩
    have west := primary hf one two
    obtain ⟨w,hw,hi⟩ := overhang h ha hb ne za zb (.inl eq) mb sz hf
      (by intro v;rw [west,abs_neg])
    apply use w hw F hf
    have e : (F (a.place p₄).pt).1 - (F z.pt).1 = a.scale*((1+r)/4) := by
      rw [← Prod.fst_sub,← hf.sub,eq,placed_diff,hf.scalar,Prod.smul_fst,smul_eq_mul,west]
      simp [p₄,p₂,Model.c];ring
    linarith only [e,hi,mul_pos a.pos (show 0<(1+r)/4 by linarith [r_lo])]
  refine ⟨a.place p₁,by simp [corners],?_⟩
  intro F hf
  rcases le_or_gt (F (a.place p₁).pt).1 (F (a.place p₅).pt).1 with one|one
  · exact ⟨_,keep five (test _ _ (.inr (.inr (.inr ⟨rfl,rfl⟩)))),one⟩
  rcases le_or_gt (F (a.place p₁).pt).1 (F (a.place p₀).pt).1 with two|two
  · exact ⟨_,keep zero (test _ _ (.inr (.inr (.inl ⟨rfl,rfl⟩)))),two⟩
  have east := mirror_primary hf one two
  obtain ⟨w,hw,hi⟩ := overhang h ha hb ne za zb (.inr eq) mb sz hf (by intro v;rw [east])
  apply use w hw F hf
  have e : (F (a.place p₁).pt).1 - (F z.pt).1 = a.scale*((1+r)/4) := by
    rw [← Prod.fst_sub,← hf.sub,eq,placed_diff,hf.scalar,Prod.smul_fst,smul_eq_mul,east]
    simp [p₁,p₃,Model.c];ring
  linarith only [e,hi]

end Oct.Fill
#print axioms Oct.Fill.overhang
#print axioms Oct.Fill.drop_tip
