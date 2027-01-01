import OctFillLoad
import OctFillLoads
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

/-- A choice of an old bottleneck route and a norming form per nonlocal
contact. A support may be chosen independently at a tied face. -/
structure Charges (s : Finset Plane) (P : List Block) where
  face : Plane × Plane → V →ₗ[ℝ] ℝ
  branch : Plane × Plane → List Block
  lies : ∀ x y, Remote s P x y → ∀ d, face (x,y) d ≤ N d
  touches : ∀ x y, Remote s P x y → face (x,y) (x.pt-y.pt)=dist x y
  uses : ∀ x y, Remote s P x y → Route (branch (x,y)) (dist x y) x y
  old : ∀ x y, Remote s P x y → ∀ b∈branch (x,y), b∈P

variable (c : Charges s P)

def tickets : Finset ((Plane×Plane)×Block) :=
  ((Edges s P) ×ˢ P.toFinset).filter (fun i =>
     i.2 ∈ c.branch i.1 ∧ i.2.scale=dist i.1.1 i.1.2)

def work (h : Velocity) (i : ↥(tickets c)) : ℝ :=
  c.face i.val.1 (h.delta i.val.1.1-h.delta i.val.1.2)-h.rate i.val.2

def ranges : Submodule ℝ (↥(tickets c) → ℝ) where
  carrier := {v | ∃ h, Anchored h P ∧ work c h=v}
  zero_mem' := by
    refine ⟨⟨fun _ => 0,fun _ => 0⟩,?_,?_⟩
    · intro b mb i mi;simp
    funext i;simp [work]
  add_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨⟨fun x => u.delta x+v.delta x,fun b => u.rate b+v.rate b⟩,?_,?_⟩
    · intro b mb i mi
      simp only [hu _ mb _ mi,hv _ mb _ mi,add_smul];abel
    funext i
    simp only [work,Pi.add_apply,show ∀ x y z w : V, x+y-(z+w)=(x-z)+(y-w) by intros;abel,
      map_add];ring
  smul_mem' := by
    rintro k _ ⟨v,hv,rfl⟩
    refine ⟨⟨fun x => k • v.delta x,fun b => k*v.rate b⟩,?_,?_⟩
    · intro b mb i mi
      simp only [hv _ mb _ mi,smul_add,mul_smul]
    funext i
    simp only [work,Pi.smul_apply,← smul_sub,map_smul,smul_eq_mul];ring

def Pressure :=
  ∃ w : ↥(tickets c) → ℝ, Mixture w ∧
    ∀ h : Velocity, Anchored h P → ∑ i, w i * work c h i = 0

theorem weak_margin {h : Velocity}
    (open' : ∀ i : ↥(tickets c), 0 ≤ work c h i ∧
      (external a i.val.1.1 i.val.1.2 → 0<work c h i)) : Good s P h a := by
  intro x y edge
  let I := (c.branch (x,y)).toFinset.filter (fun b => b.scale=dist x y)
  have ready (b : Block) (mb : b∈I) :
      h.rate b≤c.face (x,y) (h.delta x-h.delta y) ∧
      (external a x y → h.rate b<c.face (x,y) (h.delta x-h.delta y)) := by
    obtain ⟨m,e⟩ := mem_filter.mp mb
    rw [List.mem_toFinset] at m
    have ticket : ((x,y),b) ∈ tickets c := mem_filter.mpr
      ⟨mem_product.mpr ⟨remote_pair.mpr edge,List.mem_toFinset.mpr (c.old _ _ edge _ m)⟩,m,e⟩
    have r := open' ⟨_,ticket⟩
    exact ⟨sub_nonneg.mp r.1,fun gate => sub_pos.mp (r.2 gate)⟩
  have choose : ∃ fee : ℝ, fee ≤ c.face (x,y) (h.delta x-h.delta y) ∧
      (external a x y → fee<c.face (x,y) (h.delta x-h.delta y)) ∧
      ∀ b∈I, h.rate b≤fee := by
    by_cases ok : I.Nonempty
    · obtain ⟨b,hb,largest⟩ := I.exists_max_image h.rate ok
      exact ⟨_,(ready _ hb).1,(ready _ hb).2,largest⟩
    exact ⟨_ - 1,sub_le_self _ one_pos.le,fun _ => sub_lt_self _ one_pos,fun b mb => (ok ⟨b,mb⟩).elim⟩
  obtain ⟨fee,cost,gap,high⟩ := choose
  refine ⟨_,_,c.lies _ _ edge,c.touches _ _ edge,cost,gap,?_⟩
  apply (c.uses _ _ edge).mono _ le_rfl
  intro b mb
  exact List.mem_filter.mpr ⟨c.old _ _ edge _ mb,
    decide_eq_true (fun eq => high _ (mem_filter.mpr ⟨List.mem_toFinset.mpr mb,eq⟩))⟩

theorem pressure_or_open {m : ℕ} (p : Layout s A P) (pick : a∈P)
    (alone : ∀ b∈P, a.place p₅∈b.sites → b=a) (slots : P.length≤m) :
    Pressure c ∨ Approx s P m := by
  rcases alternative (ranges c) with ⟨_,⟨h,lock,rfl⟩,step⟩|⟨w,mix,eq⟩
  · exact .inr (simultaneous p pick alone lock (weak_margin c (fun i => ⟨(step i).le,fun _ => step i⟩)) slots)
  exact .inl ⟨_,mix,fun h lock => eq _ ⟨h,lock,rfl⟩⟩

end Motion
end Oct.Fill
#print axioms Oct.Fill.Motion.pressure_or_open
