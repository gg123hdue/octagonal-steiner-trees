import OctFillBend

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



namespace Bend

private theorem tip (ha : x∈a.sites) :
    ∃ v : V, a.orient v=(a.place p₅).pt-x.pt ∧ Cone v ∧ N v ≤ a.scale*(2+u) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  rw [←check_terminals] at hv
  refine ⟨a.scale • (p₅.pt-v.pt),?_,?_,?_⟩
  · rw [a.symmetry.scalar,placed_diff]
  · unfold Cone
    rw [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,abs_mul,abs_of_pos a.pos]
    exact mul_le_mul_of_nonneg_left (tip_vec hv).1 a.pos.le
  rw [N_smul,abs_of_pos a.pos]
  apply mul_le_mul_of_nonneg_left _ a.pos.le
  change dist p₅ v ≤ _
  rw [dist_comm]
  simp only [Model.six,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [d05,d15,d25,d35,d45,dist_self] <;> simp only [u] <;> linarith only [r_lo,r_hi]

private theorem depth (hf : Gentle F) (v : V) (ok : 0≤v.2) (h : N v ≤ a.scale*(2+u)) :
    0 ≤ a.scale * (p₅.pt-p₀.pt).2 + (F v).2 := by
  have bound := (fst_le_N v).trans h
  have budget : u*(a.scale*(2+u)) ≤ a.scale * (p₅.pt-p₀.pt).2 := by
    simp [p₅,p₀,Model.c,Model.b,u]
    have eq := congrArg (fun x => a.scale*x) r_sq
    linarith only [eq,a.pos,mul_lt_mul_of_pos_left r_hi a.pos]
  have good := (mul_le_mul_of_nonneg_left bound u_pos.le).trans budget
  rcases hf v with flat|left|right
  · linarith only [flat,ok,good,mul_nonneg u_pos.le (abs_nonneg v.1)]
  · linarith only [left,good,mul_nonneg u_pos.le ok,mul_le_mul_of_nonneg_left (le_abs_self v.1) u_pos.le]
  linarith only [right,good,mul_nonneg u_pos.le ok,mul_le_mul_of_nonneg_left (neg_le_abs v.1) u_pos.le]

def Safe (d : ℝ) (v : V) := 0≤v.2 ∧ 0≤v.2+d*v.1

theorem chosen (mz : z∈s) {d : ℝ} (d1 : |d|=1) (mF : Move F)
    (protect : ∀ x∈s, dist x z = level s x z → ∃ v, F v=z.pt-x.pt ∧ Safe d v) : Outlet s := by
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp d1 with rfl|rfl
  · apply wedge mz mF
    intro x mx _ hit
    obtain ⟨v,e,u,w⟩ := protect _ mx hit
    exact ⟨_,e,u,by linarith only [w]⟩
  apply wedge mz (mF.comp flipX_move)
  intro x mx _ hit
  obtain ⟨v,e,u,w⟩ := protect _ mx hit
  exact ⟨(-v.1,v.2),by change F (- -v.1,v.2)=_;rw [neg_neg];exact e,u,
     show -v.2 ≤ -v.1 from by linarith only [w]⟩


variable {c : Block}

private theorem good_side {d : ℝ} (hd : |d|=1) {v : V} (hv : Cone v) :
    0≤v.2+d*v.1 := by
  have h := neg_le_abs (d*v.1)
  rw [abs_mul,hd,one_mul] at h
  linarith only [h,show |v.1| ≤ v.2 from hv]

theorem local_route (tip_in : a.place p₅ ∈ s)
    (ab : a.place p₀=b.place p₅) (bc : b.place p₀=c.place p₅)
    (first : Gap a b) (second : Gap b c) (big : c.scale ≤ a.scale)
    (toward : ∀ x∈s, dist x (a.place p₅) = level s x (a.place p₅) →
      x∈a.sites ∨ x∈b.sites ∨ x∈c.sites) : Outlet s := by
  obtain ⟨H,mH,L,R⟩ := a.symmetry.inverse
  obtain ⟨I,mI,LB,RB⟩ := b.symmetry.inverse
  let M := fun v => H (b.orient v)
  let J := fun v => I (c.orient v)
  have mM : Move M := mH.comp b.symmetry
  have mJ : Move J := mI.comp c.symmetry
  have tM : Gentle M := turn first mH L
  have tJ : Gentle J := turn second mI LB
  obtain ⟨d,hd,tell⟩ := sides mM tM mJ tJ
  apply chosen tip_in hd a.symmetry
  intro x mx close
  rcases toward x mx close with ma|other
  · obtain ⟨v,eq,cv,_⟩ := tip ma
    exact ⟨v,eq,(abs_nonneg _).trans cv,good_side hd cv⟩
  let head := a.scale • (p₅.pt-p₀.pt)
  have start : a.orient head=(a.place p₅).pt-(b.place p₅).pt := by
    rw [←ab,placed_diff,a.symmetry.scalar]
  have up : 0≤head.2 := mul_nonneg a.pos.le (model_wide (show p₀∈Model.six by simp [Model.six])).1
  have along := good_side hd (show Cone head from by
    unfold head Cone
    rw [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,abs_mul,abs_of_pos a.pos]
    exact mul_le_mul_of_nonneg_left (tip_vec (show p₀∈Model.six by simp [Model.six])).1 a.pos.le)
  rcases other with mb|mc
  · obtain ⟨v,eq,cv,_⟩ := tip mb
    refine ⟨head+M v,?_,?_,?_⟩
    · rw [a.symmetry.add_eq,start,show a.orient (M v)=b.orient v from R _,eq,sub_add_sub_cancel]
    · exact add_nonneg up (ahead tM cv)
    rw [Prod.fst_add,Prod.snd_add,mul_add];linarith only [along,(tell _ cv).1]
  obtain ⟨v,ev,cv,_⟩ := tip (a:=b) b.mark0
  obtain ⟨w,ew,co,short⟩ := tip mc
  have progress : 0≤(J w).2 := ahead tJ co
  have cap : N (J w) ≤ a.scale*(2+u) := by
    rw [mJ.norm]
    exact short.trans (mul_le_mul_of_nonneg_right big (by linarith [u_pos]))
  have depth' : 0≤head.2+(M (J w)).2 := depth tM _ progress cap
  refine ⟨head+M v+M (J w),?_,?_,?_⟩
  · rw [a.symmetry.add_eq,a.symmetry.add_eq,start,show a.orient (M v)=b.orient v from R _,
      show a.orient (M (J w))=b.orient (J w) from R _,show b.orient (J w)=c.orient w from RB _,
      ev,ew,bc,sub_add_sub_cancel,sub_add_sub_cancel]
  · rw [Prod.snd_add,Prod.snd_add];linarith only [depth',ahead tM cv]
  simp only [Prod.fst_add,Prod.snd_add,mul_add]
  linarith only [along,(tell _ cv).1,(tell _ co).2]

end Bend
end Oct.Fill
#print axioms Oct.Fill.Bend.local_route
