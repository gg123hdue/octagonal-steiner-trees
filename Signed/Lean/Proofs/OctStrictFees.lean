import OctStrictBase

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Direct.Tie
open Oct.Lattice Oct.Marked Oct.Motion.PlaneLift Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
local notation "Net" => List (Plane × Plane)
variable {s t : Finset Plane} {K L : Net}
variable {O E a b : Plane}

theorem Base.fee_total (h : Base s K) (x : Plane) (f : Plane → ℝ) :
    weight (fee x f) K = ∑ i ∈ neighbours K x, f i := by
  have nz : (through x K).Nodup := h.nodup.filter _
  have inj : Set.InjOn (other x) (↑(through x K).toFinset) := by
    apply Finset.injOn_of_card_image_eq
    rw [List.toFinset_card_of_nodup nz]
    exact h.degree _
  rw [fee_list,neighbours,sum_image inj,List.sum_toFinset _ nz]

theorem Base.bill (h : Base s K) (d : Plane → Plane → ℝ)
    (sym : ∀ x y, d x y = d y x)
    (oe : E ∈ neighbours K O) (aa : a ∈ (neighbours K O).erase E)
    (p q : Plane) (B : Plane → Prop) :
    weight d (linkMap (ports O E a p q B) K) =
      weight d K + (d a p-d a O) + (d q p-d E O) +
        ∑ i ∈ (neighbours K E).erase O, if B i then d i q-d i E else 0 := by
  obtain ⟨ae,ha⟩ := mem_erase.mp aa
  have ne : E ≠ O := fun eq => h.noLoop O (eq ▸ oe)
  let r (i : Plane) := (if i=a then d a p-d a O else 0) + (if i=E then d q p-d E O else 0)
  let t (i : Plane) := if i=O then 0 else if B i then d i q-d i E else 0
  have lift (e) (he : e ∈ K) :
      d (ports O E a p q B e.1 e.2) (ports O E a p q B e.2 e.1) =
        d e.1 e.2 + fee O r e.1 e.2 + fee E t e.1 e.2 := by
    obtain ⟨i,j⟩ := e
    have ij : i ≠ j := h.distinct he
    have core (x : Plane) : x=O ∨ x=E ∨ (x≠O ∧ x≠E) := by tauto
    rcases core i with hi|hi|⟨i1,i2⟩ <;> rcases core j with hj|hj|⟨j1,j2⟩ <;>
      subst_vars <;> try contradiction
    all_goals
      simp only [ports,fee,r,t]
      grind
  rw [map_fee lift,h.fee_total,h.fee_total]
  simp only [r,t,Finset.sum_add_distrib,Finset.sum_ite_eq',
      ite_eq_left ha,ite_eq_left oe]
  rw [← Finset.sum_erase_add _ _ (neighbour_symm oe)]
  simp only [ite_true,add_zero,add_assoc]
  congr 1
  congr 1
  congr 1
  exact sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1

theorem Base.around_cost (h : Base s K) (d : Plane → Plane → ℝ) (H : V → ℝ)
    (sym : ∀ x y, d x y = d y x)
    (form : ∀ x y, d x y = H (x.pt-y.pt))
    (oe : E ∈ neighbours K O) (aa : a ∈ (neighbours K O).erase E)
    (bb : b ∈ (neighbours K E).erase O) (P Q : V) :
    weight d (around O E a (addAt O P) (addAt E Q) (· = b) K) =
      weight d K + CrossDelta H O E a b P Q := by
  rw [around,weight_cons,weight_cons,h.bill d sym oe aa,Finset.sum_ite_eq',
    ite_eq_left bb,CrossDelta]
  simp only [form,addAt,add_sub_cancel_left,sub_add_eq_sub_sub,
    add_sub_right_comm E.pt Q O.pt]
  ring

theorem Base.beyond_cost (h : Base s K) (d : Plane → Plane → ℝ) (H : V → ℝ)
    (sym : ∀ x y, d x y = d y x)
    (form : ∀ x y, d x y = H (x.pt-y.pt))
    (oe : E ∈ neighbours K O) (aa : a ∈ (neighbours K O).erase E)
    (P Q : V) :
    weight d (beyond O E a (addAt O P) (addAt E Q) K) =
      weight d K + TripodDelta H O E a (neighbours K E) P Q := by
  rw [beyond,weight_cons,h.bill d sym oe aa,TripodDelta]
  simp only [ite_true,form,addAt,add_sub_cancel_left,sub_add_eq_sub_sub,
    add_sub_right_comm E.pt Q O.pt]
  ring

theorem Base.star (h : Base s K) (O : Plane) : StarOK O (neighbours K O) := by
  refine ⟨h.noLoop O,?_⟩
  intro a ha E oe ne P
  let p := addAt O P
  have aa : a ∈ (neighbours K O).erase E := mem_erase.mpr ⟨ne,ha⟩
  have work := h.primary.trans_le (steiner_le Oct.Motion.PlaneLift.travel
    (around_network h.spans O E a p E (fun _ => False)))
  rw [around,weight_cons,weight_cons,h.bill dist dist_comm oe aa,
    dist_self] at work
  have eq : dist p O = N P := by simp [p,addAt,Plane.dist_def]
  rw [eq] at work
  simp only [p,Plane.dist_def,addAt,sub_add_eq_sub_sub,ite_false,Finset.sum_const_zero]
    at work
  linarith only [work]

theorem Base.degree_max (h : Base s K) (O : Plane) : (neighbours K O).card ≤ 4 :=
  degree_le_four (fun _ hi _ hj ne => (h.star O).compatible hi hj ne)

theorem Base.no_two (h : Base s K) (oe : E ∈ neighbours K O)
    (ca : (neighbours K O).card = 4) (cb : (neighbours K E).card = 4) : False := by
  obtain ⟨a,ma,b,mb,P,Q,_,_,drop⟩ := star_cross (h.star O) (h.star E) oe
    (neighbour_symm oe) ca cb (show (0:ℝ)<1 from zero_lt_one)
  have low := h.primary.trans_le (steiner_le travel (around_network h.spans O E a
    (addAt O P) (addAt E Q) (· = b)))
  rw [h.around_cost dist N dist_comm Plane.dist_def oe ma mb P Q] at low
  linarith only [low,drop]

end Oct.Direct.Tie
#print axioms Oct.Direct.Tie.Base.star
#print axioms Oct.Direct.Tie.Base.no_two
