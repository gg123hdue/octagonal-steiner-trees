import OctFillSlide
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


open Metric

theorem gain {v : V} (south : v.2<0) (pos : 0<k) : N v < N (v-k • p₅.pt) := by
  have one : 0<p₅.pt.2 := by simp [p₅,Model.c,Model.b];linarith [r_lo]
  have two : p₅.pt.1<0 := by simp [p₅,Model.c,Model.b];linarith [r_lo]
  have arm : 0 < p₅.pt.1+q*p₅.pt.2 := by
    simp [p₅,Model.c,Model.b,q];linarith only [r_lo,r_hi,r_sq]
  have rail : 0 < q*p₅.pt.1+p₅.pt.2 := by
    linarith only [arm,two,one,mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr q_lt.le) (show p₅.pt.1-p₅.pt.2 ≤ 0 by linarith)]
  have slack : |v.1| + k*p₅.pt.1 ≤ |v.1-k*p₅.pt.1| := by
    have h := abs_add_le (v.1-k*p₅.pt.1) (k*p₅.pt.1)
    rw [sub_add_cancel,abs_of_neg (mul_neg_of_pos_of_neg pos two)] at h
    linarith
  rw [N_as_max,N_as_max,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,
    abs_of_neg south,abs_of_neg (sub_neg.mpr (south.trans (mul_pos pos one)))]
  apply max_lt
  · exact lt_of_lt_of_le (by linarith only [slack,mul_pos pos arm]) (le_max_left _ _)
  exact lt_of_lt_of_le (by linarith only [mul_le_mul_of_nonneg_left slack q_nn,mul_pos pos rail])
    (le_max_right _ _)

theorem base_wide {i : Plane} (m : i∈Model.six) :
    0 ≤ (p₅.pt-i.pt).2 ∧ -(p₅.pt-i.pt).2 ≤ -(p₅.pt-i.pt).1 := by
  simp only [Model.six,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c] <;> first | (constructor <;> linarith only [r_lo,r_hi]) | (left;linarith only [r_lo,r_hi])

def Lone (s : Finset Plane) (A : Assembly.Matrix) (a : Block) :=
  ∃ y, ∀ x∈s, x≠a.place p₀ → ∀ i∈Model.six, i≠p₀ →
    max (A x (a.place p₀)) a.scale = dist x (a.place i) → i=p₅ ∧ x=y

theorem lone_pair {m : ℕ} (p : Layout s A P) (root : a.place p₀∈s) (old : Coherent s A a)
    (join : Layout (s∪a.sites) B (P++[a])) (single : Lone s A a) (slots : (P++[a]).length ≤ m) :
    Approx (s∪a.sites) (P++[a]) m := by
  obtain ⟨y,only⟩ := single
  obtain ⟨G,mg,left,right⟩ := a.symmetry.inverse
  let w := G ((a.place p₅).pt-y.pt)
  by_cases down : w.2 < 0
  · apply open_leaf p root old _ slots
    intro x hx ne i hi nz tight e he gap
    obtain ⟨eqi,eqx⟩ := only _ hx ne _ hi nz tight
    subst i x
    rw [dist_comm,dist_comm y,Plane.dist_def,Plane.dist_def,shift,sub_right_comm,
      ← mg.norm ((a.place p₅).pt-y.pt),← mg.norm (((a.place p₅).pt-y.pt)-e • a.orient p₅.pt),mg.sub ((a.place p₅).pt-y.pt) _,mg.scalar,left]
    exact gain down he

  apply approx_of_fill (fillable join slots (.inl ?_))
  have tip := site a (show p₅ ∈ Model.six by simp [Model.six])
  have at0 := site a (show p₀ ∈ Model.six by simp [Model.six])
  have diff : p₀≠p₅ := by intro eq;have dd:=Model.d05;rw [eq,dist_self] at dd;linarith [u_pos]
  have lone (x : Plane) (hx : x∈s∪a.sites) (no : x∉a.sites)
      (eq : dist x (a.place p₅) = level (s∪a.sites) x (a.place p₅)) : x=y := by
    have present := (mem_union.mp hx).resolve_right no
    have miss := fun k : x=a.place p₀ => no (k.symm ▸ at0)
    have upper := (ultra (s∪a.sites)).tri x (a.place p₀) (a.place p₅)
    refine (only x present miss p₅ (by simp [Model.six]) diff.symm
      (le_antisymm (old _ present miss _ (by simp [Model.six]) diff.symm) ?_)).2
    rw [eq]
    apply upper.trans
    have c := restrict (subset_union_left (s₁:=s) (s₂:=a.sites)) present root
    have e := restrict (subset_union_right (s₁:=s) (s₂:=a.sites)) at0 tip
    rw [p.tracks _ present _ root] at c
    rw [a.level_eq _ at0 _ tip,Block.threshold,ite_eq_right (fun h => diff (a.inj h))] at e
    exact max_le_max c e
  have pivot' := mem_union_right s tip
  by_cases side : -w.2≤w.1
  · apply wedge pivot' a.symmetry
    intro x hx _ eq
    by_cases here : x∈a.sites
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp here
      obtain ⟨lo,ok⟩ := model_wide (by rwa [check_terminals])
      refine ⟨a.scale • (p₅.pt-i.pt),(a.symmetry.scalar _ _).trans (placed_diff a p₅ i).symm,mul_nonneg a.pos.le lo,?_⟩
      simp only [Prod.smul_snd,Prod.smul_fst,smul_eq_mul,← mul_neg]
      exact mul_le_mul_of_nonneg_left ok a.pos.le
    rw [lone _ hx here eq]
    exact ⟨w,right _,le_of_not_gt down,side⟩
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
  rw [lone _ hx here eq]
  refine ⟨(-w.1,w.2),?_,le_of_not_gt down,?_⟩
  · change a.orient (- -w.1,w.2)=_
    rw [neg_neg];exact right _
  linarith

end Oct.Fill
#print axioms Oct.Fill.lone_pair
