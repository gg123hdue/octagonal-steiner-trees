import OctFillLocked
import OctForces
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

def supported (f : V) : V →ₗ[ℝ] ℝ where
  toFun := Oct.Pressure.dot f
  map_add' := dot_add' f
  map_smul' := fun t x => dot_smul' t f x

/-- The support and path choices in the dual test are nonvacuous. -/
theorem charges_exist (p : Layout s A P) : Nonempty (Charges s P) := by
  choose m eq using (fun x : Plane×Plane => cov_attain (x.1.pt-x.2.pt))
  refine ⟨⟨fun e => supported (cov (m e)),fun _ => P,fun _ _ _ v => cov_le _ v,?_,?_,?_⟩⟩
  · intro x y _;exact eq (x,y)
  · intro x y hit
    rw [← hit.2.2.1];exact p.route _ hit.1 _ hit.2.1
  exact fun _ _ _ _ m => m

/-- A failure blocks every free acute tip, with every selection of
norming forms and every selection of bottleneck routes. -/
def BoundAt (s : Finset Plane) (P : List Block) :=
  ∀ (c : Charges s P) (a : Block), a∈P → (∀ b∈P, a.place p₅∈b.sites → b=a) →
    Pressure c ∧ ∃ i : ↥(tickets c), external a i.val.1.1 i.val.1.2 ∧ stuckAt c i

theorem jammed {m : ℕ} (p : Layout s A P) (slots : P.length≤m) (bad : ¬Approx s P m) :
    BoundAt s P := by
  intro c a ma alone
  exact ⟨(pressure_or_open c p ma alone slots).resolve_right bad,
    locked_or_open c p ma alone slots bad⟩

def Difficult (s : Finset Plane) (P : List Block) : Prop :=
  3≤P.length ∧ ¬Outlet s ∧ (¬∃ x, ∀ v w, Remote s P v w → v=x ∨ w=x) ∧
  (∀ H : Finset Block, (∀ a∈H, ∃ z, LeafMark s P a z) → 2*H.card≤(Edges s P).card) ∧
  (∀ a z, LeafMark s P a z → ¬ExternalHub s P a z) ∧ BoundAt s P

theorem structural {m : ℕ} (p : Layout s A P) (slots : P.length≤m) (bad : ¬Approx s P m) :
    Difficult s P := by
  refine ⟨?_,?_,fun e => bad (fan p slots e),leaf_count p slots bad,?_,jammed p slots bad⟩
  · by_contra! h
    exact bad (approx_of_fill (fillable p slots (.inl (two p (by omega)))))
  · exact fun out => bad (approx_of_fill (fillable p slots (.inl out)))
  rintro a z ⟨_,_,d,w,order⟩ open'
  exact bad (peripheral p d w order open' slots)

open Metric

theorem reduce_budget {m : ℕ} {K : ℝ} (nn : 0≤K) :
    Budget m K ↔ Fixed m K ∧
      ∀ {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block},
        Layout s A P → Layout t B Q → P.length ≤ m → Q.length ≤ m →
        ((P.length < m ∧ Difficult s P) ∨ (Q.length < m ∧ Difficult t Q)) →
        hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ K * hausdorffDist (ink P) (ink Q) := by
  constructor
  · intro all
    constructor
    · intro _ _ _ _ _ _ p q lp lq;exact all p q lp.le lq.le
    intro _ _ _ _ _ _ p q lp lq _;exact all p q lp lq
  rintro ⟨test,blocked⟩ l t C U L R p q lp lq
  by_contra! fail
  apply fail.not_ge
  apply blocked p q lp lq
  exact (budget_reduction nn test p q lp lq fail).imp (fun a => ⟨a.1,structural p lp a.2⟩)
    (fun b => ⟨b.1,structural q lq b.2⟩)

end Motion
end Oct.Fill
#print axioms Oct.Fill.Motion.charges_exist
#print axioms Oct.Fill.Motion.reduce_budget
