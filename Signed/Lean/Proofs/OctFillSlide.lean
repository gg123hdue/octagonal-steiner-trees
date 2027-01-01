import OctFillTrim

/-! A finite directional test on a leaf. Only tight old pairs must open,
and all strict inequalities persist for sufficiently small steps. -/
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

def Coherent (s : Finset Plane) (A : Assembly.Matrix) (a : Block) :=
  ∀ x∈s, x≠a.place p₀ → ∀ i∈Model.six, i≠p₀ →
    max (A x (a.place p₀)) a.scale ≤ dist x (a.place i)

def Slides (s : Finset Plane) (A : Assembly.Matrix) (a : Block) :=
  ∀ x∈s, x≠a.place p₀ → ∀ i∈Model.six, i≠p₀ →
    max (A x (a.place p₀)) a.scale = dist x (a.place i) →
      ∀ e : ℝ, 0<e → ∀ he : e<a.scale, dist x (a.place i) < dist x ((trim a e he).place i)

theorem project_test
    (test : ∀ x∈s, ∀ y∈a.sites, max (A x (a.place p₀)) (a.threshold (a.place p₀) y) ≤ dist x y) :
    Coherent s A a := by
  intro x hx _ i hi ne
  have e := test x hx _ (site a hi)
  rwa [Block.threshold,ite_eq_right (fun h => ne (a.inj h.symm))] at e

private theorem clear_join (p : Layout s A P) (root : a.place p₀∈s)
    (cross : ∀ x∈s, x≠a.place p₀ → ∀ i∈Model.six, i≠p₀ →
      max (A x (a.place p₀)) a.scale ≤ dist x (a.place i)) :
    Layout (s ∪ a.sites) (fuse s (a.place p₀) A a.threshold) (P++[a]) := by
  have tip := site a (show p₀ ∈ Model.six by simp [Model.six])
  have meet : s∩a.sites={a.place p₀} := by
    ext w
    rw [mem_inter,mem_singleton]
    refine ⟨?_,by rintro rfl;exact ⟨root,tip⟩⟩
    rintro ⟨hw,mw⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp mw
    rw [← check_terminals] at hv
    by_contra ne
    have fee := cross _ hw ne v hv (fun e => ne (congrArg a.place e))
    rw [dist_self] at fee
    exact a.pos.not_ge ((le_max_right ..).trans fee)
  have d : Divide (s∪a.sites) s a.sites (a.place p₀) :=
    ⟨rfl,meet,Images.two p,by rw [a.card];decide⟩
  apply Layout.join d p (Layout.one a)
  intro x hx y hy
  by_cases l : x = a.place p₀
  · subst x
    rw [← p.tracks _ root _ root,← a.level_eq _ tip _ hy,(ultra _).self]
    exact max_le dist_nonneg (under tip hy)
  by_cases k : y = a.place p₀
  · subst y
    rw [← p.tracks _ hx _ root,Block.threshold,ite_eq_left rfl]
    exact max_le (under hx root) dist_nonneg
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [← check_terminals] at hv
  rw [Block.threshold,ite_eq_right (Ne.symm k)]
  exact cross x hx l v hv (fun e => k (congrArg a.place e))

private theorem slack (s : Finset Plane) (A : Assembly.Matrix) (a : Block) :
    ∃ d : ℝ, 0<d ∧ ∀ x∈s, ∀ i∈Model.six, max (A x (a.place p₀)) a.scale < dist x (a.place i) →
      max (A x (a.place p₀)) a.scale + d ≤ dist x (a.place i) := by
  let fee (v : Plane × Plane) := max (A v.1 (a.place p₀)) a.scale
  let gap (v : Plane × Plane) := dist v.1 (a.place v.2)-fee v
  let U := (s ×ˢ Model.six).filter (fun v => 0<gap v)
  by_cases some : U.Nonempty
  · obtain ⟨v,hv,best⟩ := U.exists_min_image gap some
    refine ⟨gap v,(mem_filter.mp hv).2,?_⟩
    intro x hx i hi old
    have step := best (x,i) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hi⟩,sub_pos.mpr old⟩)
    exact le_sub_iff_add_le'.mp step
  refine ⟨1,one_pos,?_⟩
  intro x hx i hi old
  exact False.elim (some ⟨(x,i),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hi⟩,sub_pos.mpr old⟩⟩)

private theorem strict_open (p : Layout s A P) (root : a.place p₀∈s)
    (cross : ∀ x∈s, x≠a.place p₀ → ∀ i∈Model.six, i≠p₀ →
      max (A x (a.place p₀)) a.scale < dist x (a.place i)) :
    ∃ B, Layout (s ∪ a.sites) B (P++[a]) ∧ Outlet (s ∪ a.sites) := by
  have q := clear_join p root (fun x hx ne i hi nz => (cross _ hx ne i hi nz).le)
  refine ⟨_,q,host q (List.mem_append_right _ (List.mem_singleton.mpr rfl)) ?_⟩
  intro x hx no
  have old := (mem_union.mp hx).resolve_right no
  have mz := site a (show p₅∈Model.six by simp [Model.six])
  have tip := site a (show p₀∈Model.six by simp [Model.six])
  have diff : p₀≠p₅ := by intro e;have t:=Model.d05;rw [e,dist_self] at t;linarith [u_pos]
  have avoid : x≠a.place p₀ := by intro e;exact no (e.symm ▸ tip)

  have out : a.place p₅ ∉ s := by
    intro old5
    have hv := cross _ old5 (fun e => diff (a.inj e.symm)) p₅ (by simp [Model.six]) diff.symm
    rw [dist_self] at hv
    exact a.pos.not_ge ((le_max_right ..).trans hv.le)
  rw [q.tracks _ hx _ (mem_union_right _ mz)]
  change fuse s (a.place p₀) A a.threshold x (a.place p₅) < _
  unfold Assembly.fuse
  simp only [ite_eq_left old,ite_eq_right out,Block.threshold,ite_eq_right (fun e => diff (a.inj e))]
  exact cross x old avoid _ (by simp [Model.six]) diff.symm

theorem open_leaf {m : ℕ} (p : Layout s A P) (root : a.place p₀∈s) (old : Coherent s A a)
    (opens : Slides s A a) (slots : (P++[a]).length ≤ m) :
    Approx (s∪a.sites) (P++[a]) m := by
  apply approx_limit (clear_join p root old) slots
  intro D hd
  obtain ⟨δ,hδ,budget⟩ := slack s A a
  obtain ⟨R,pos,cost⟩ := bounded_model
  let e := min (a.scale/2) (min (δ/2) D / R)
  have small : e ≤ a.scale/2 := min_le_left _ _
  have he : e<a.scale := lt_of_le_of_lt small (by linarith [a.pos])
  have good : 0 < e := lt_min (half_pos a.pos) (div_pos (lt_min (half_pos hδ) hd) pos)
  let b := trim a e he
  have short (v : Plane) (hv : v∈Model.six ∨ v∈({J₀,J₁,J₂,J₃} : Finset Plane)) :
      dist (a.place v) (b.place v) ≤ min (δ/2) D := by
    rw [show b=trim a e he from rfl,drift,abs_of_pos good]
    have up := (le_div_iff₀ pos).mp (show e ≤ min (δ/2) D/R from min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left (cost _ hv) good.le).trans up
  have ask : ∀ x∈s, x≠b.place p₀ → ∀ i∈Model.six, i≠p₀ →
      max (A x (b.place p₀)) b.scale < dist x (b.place i) := by
    intro x hx ne i hi nz
    have pivot' : b.place p₀=a.place p₀ := pivot a he
    rw [pivot'] at ne ⊢
    have shrink : b.scale ≤ a.scale := sub_le_self _ good.le
    apply lt_of_le_of_lt (max_le_max le_rfl shrink)
    rcases (old _ hx ne i hi nz).eq_or_lt with eq|lt
    · exact eq.trans_lt (opens _ hx ne _ hi nz eq e good he)
    have close := (short i (.inl hi)).trans (min_le_left ..)
    rw [dist_comm (a.place i)] at close
    linarith only [budget _ hx _ hi lt,close,hδ,dist_triangle x (b.place i) (a.place i)]
  obtain ⟨C,lay,hole⟩ := strict_open p (show b.place p₀∈s by rw [show b.place p₀=a.place p₀ from pivot a he];exact root) ask
  have near := drift_near a b (D:=D) (fun x hx => (short x hx).trans (min_le_right ..))
  have back := drift_near b a (D:=D) (fun x hx => by rw [dist_comm];exact (short x hx).trans (min_le_right ..))
  have extend {X Y Z : Set Plane} (near : Within X Y D) : Within (Z∪X) (Z∪Y) D := by
    intro x hx
    rcases hx with h|h
    · exact ⟨x,.inl h,by rw [dist_self];exact hd.le⟩
    obtain ⟨y,hy,e⟩ := near x h
    exact ⟨y,.inr hy,e⟩
  refine ⟨_,C,_,lay,by simp,hole,?_,?_⟩
  · rw [coe_union,coe_union]
    exact hausdorffDist_le_of_mem_dist hd.le (extend near.1) (extend back.1)
  rw [ink_append,ink_append,ink_one,ink_one]
  exact hausdorffDist_le_of_mem_dist hd.le (extend near.2) (extend back.2)

end Oct.Fill
#print axioms Oct.Fill.open_leaf
