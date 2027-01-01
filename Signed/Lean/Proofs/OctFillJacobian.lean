import OctFillException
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


namespace Motion
open Oct.Pressure

theorem arbitrary_rates (p : Layout s A P) (σ : Block → ℝ) :
    ∃ δ : Plane → V, Anchored ⟨δ,σ⟩ P := by
  induction p with
  | one a =>
    refine ⟨fun x => (σ a/a.scale) • x.pt,?_⟩
    intro b e i _
    obtain rfl := List.mem_singleton.mp e
    change (σ b / b.scale) • (b.place i).pt =
        (σ b / b.scale) • (b.place p₀).pt + σ b • b.orient i.pt
    symm
    rw [add_comm,← eq_sub_iff_add_eq,← smul_sub,placed_diff,smul_smul,div_mul_cancel₀ _ b.pos.ne']
    simp [p₀]
  | @join s l r z A B P Q d p q test ih jh =>
    obtain ⟨v,nv⟩ := ih
    obtain ⟨w,nw⟩ := jh
    let g (x : Plane) := if x∈l then v x else v z + (w x - w z)
    have one (x : Plane) (hx : x∈l) : g x=v x := ite_eq_left hx
    have two (x : Plane) (hx : x∈r) : g x=v z + (w x - w z) := by
      by_cases h : x∈l
      · have m := mem_inter.mpr (show x∈l ∧ x∈r from ⟨h,hx⟩)
        rw [d.joint,mem_singleton] at m
        subst x;rw [one _ h,sub_self,add_zero]
      exact ite_eq_right h
    refine ⟨g,?_⟩
    intro b mb i hi
    change g (b.place i)=g (b.place p₀)+σ b • b.orient i.pt
    have mz := site b (show p₀ ∈ Model.six by simp [Model.six])
    rcases List.mem_append.mp mb with left|right
    · rw [one _ (p.tree.cover.member left (site b hi)),one _ (p.tree.cover.member left mz)]
      exact nv _ left _ hi
    rw [two _ (q.tree.cover.member right (site b hi)),two _ (q.tree.cover.member right mz)]
    have eq : w (b.place i)=w (b.place p₀)+σ b • b.orient i.pt := nw _ right _ hi
    rw [eq];abel

theorem pinned (p : Layout s A P) {v : Plane → V}
    (same : ∀ b∈P, ∀ x∈b.sites, ∀ y∈b.sites, v x=v y) (hx : x∈s) (hy : y∈s) :
    v x=v y := by
  have path := p.route _ hx _ hy
  clear hx hy
  generalize level s x y = r at path
  induction path with
  | refl => rfl
  | hop m _ u w => exact same _ m _ u _ w
  | trans _ _ i j => exact i.trans j

theorem anchored_changes {h : Velocity} (lock : Anchored h P)
    (mb : a∈P) (mx : x∈a.sites) (my : y∈a.sites) :
    h.delta x-h.delta y=h.rate a • (a.scale⁻¹ • (x.pt-y.pt)) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp mx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp my
  rw [← check_terminals] at hi hj
  rw [lock _ mb _ hi,lock _ mb _ hj,add_sub_add_left_eq_sub,← smul_sub,← a.symmetry.sub]
  rw [placed_diff,inv_smul_smul₀ a.pos.ne']

theorem axes_exist (p : Layout s A P) :
    ∃ family : Block → Velocity, ∀ b, Anchored (family b) P ∧
      ∀ c, (family b).rate c = if b=c then 1 else 0 := by
  choose data ok using fun b : Block => arbitrary_rates p (fun c => if b=c then 1 else 0)
  exact ⟨fun b => ⟨data b,fun c => if b=c then 1 else 0⟩,fun b => ⟨ok b,fun _ => rfl⟩⟩

theorem expand_delta (p : Layout s A P) {family : Block → Velocity}
    (base : ∀ b, Anchored (family b) P ∧ ∀ c, (family b).rate c = if b=c then 1 else 0)
    {h : Velocity} (lock : Anchored h P) (x : Plane) (hx : x∈s) (y : Plane) (hy : y∈s) :
    h.delta x-h.delta y=∑ b∈P.toFinset, h.rate b • ((family b).delta x-(family b).delta y) := by
  let v (x : Plane) := h.delta x-∑ b∈P.toFinset, h.rate b • (family b).delta x
  have steady (a : Block) (ma : a∈P) (x : Plane) (mx : x∈a.sites) (y : Plane) (my : y∈a.sites) :
      v x = v y := by
    rw [← sub_eq_zero,show v x-v y=h.delta x-h.delta y-
      (∑ b∈P.toFinset, h.rate b • ((family b).delta x-(family b).delta y)) by
        simp only [v,smul_sub,sum_sub_distrib];abel]
    rw [sum_eq_single a,sub_eq_zero]
    · rw [anchored_changes lock ma mx my,anchored_changes (base a).1 ma mx my,(base a).2,ite_eq_left rfl,one_smul]
    · intro b _ ne
      rw [anchored_changes (base b).1 ma mx my,(base b).2,ite_eq_right ne,zero_smul,smul_zero]
    exact fun no => (no (List.mem_toFinset.mpr ma)).elim
  have eq := pinned p steady hx hy
  simp only [v] at eq
  simp only [smul_sub,sum_sub_distrib]
  rw [sub_eq_iff_eq_add] at eq ⊢
  rw [eq];abel

end Motion
end Oct.Fill
#print axioms Oct.Fill.Motion.arbitrary_rates
#print axioms Oct.Fill.Motion.expand_delta
