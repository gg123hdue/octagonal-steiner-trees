import MotionTiltRate
import MotionTiltReward
import BridgeFixedCompact

/-! Simultaneous choice over all admissible triangulations. At a
fixed maximum we retain the signed tree and all its lifted vertices.
The compact domain is a projection of the full fixed-state space. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Oct.MST Oct.Bridge.Rooted Filter
open scoped Topology
namespace Oct.Motion.Tilt

variable {V : Type} [DecidableEq V] [Fintype V]
    {M J : Type} [Fintype M] [Fintype J]
    (A : Tree M J) (T : Mesh V) (a : Option M ↪ V)

def domain : Set (V → XY) :=
  {p | ∃ s l Y, Frozen A T a p s l Y}

theorem domain_compact : IsCompact (domain A T a) := by
  have e : domain A T a = Prod.fst '' states A T a := by
    ext p
    constructor
    · rintro ⟨s,l,Y,h⟩
      exact ⟨(p,(l,s),Y),h,rfl⟩
    · rintro ⟨⟨q,⟨l,s⟩,Y⟩,h,rfl⟩
      exact ⟨s,l,Y,h⟩
  rw [e]
  exact (states_compact A T a).image continuous_fst

def equal (s : Finset V) (α : ℝ) : Set (V → XY) :=
  domain A T a ∩ {p | α * price (base T p) s = 1}

theorem equal_compact (s : Finset V) (α : ℝ) : IsCompact (equal A T a s α) :=
  (domain_compact A T a).inter_right
    (isClosed_eq (continuous_const.mul (price_cont T s)) continuous_const)

variable {T} (s : Finset V) (α : ℝ) (n : ℕ)

def objective (D : Reward T) (p : V → XY) : ℝ :=
  α * price (T.delta n p) s + eps n * D.smooth n p

theorem objective_cont (D : Reward T) : Continuous (objective s α n D) :=
  (continuous_const.mul (smooth_cont T s n)).add (continuous_const.mul (D.cont_smooth n))

theorem reference (D : Reward T) {p : V → XY} (ha : 0 ≤ α)
    (eq : α * price (base T p) s = 1) :
    1 + eps n * D.goal p ≤ objective s α n D p :=
  add_le_add (eq.ge.trans (mul_le_mul_of_nonneg_left (compare T s n p).1 ha))
    (mul_le_mul_of_nonneg_left (D.mono n p) (eps_pos n).le)

variable {A a} {S : Set (Mesh V)} (fin : S.Finite) (D : ∀ T : Mesh V, Reward T)

include fin in
theorem choose_equal (ne : ∃ T ∈ S, (equal A T a s α).Nonempty) :
    ∃ T ∈ S, ∃ p ∈ equal A T a s α, ∀ U ∈ S, ∀ q ∈ equal A U a s α,
      (D U).goal q ≤ (D T).goal p ∧
      ((D U).goal q = (D T).goal p → radii q ≤ radii p) :=
  choose_max fin (fun T _ => equal_compact A T a s α) ne (fun T => (D T).goal)
    (fun T _ => (D T).cont.continuousOn)

include fin in
theorem choose_frozen (ne : ∃ T ∈ S, (domain A T a).Nonempty) :
    ∃ T ∈ S, ∃ p ∈ domain A T a, ∀ U ∈ S, ∀ q ∈ domain A U a,
      objective s α n (D U) q ≤ objective s α n (D T) p ∧
      (objective s α n (D U) q = objective s α n (D T) p → radii q ≤ radii p) :=
  choose_max fin (fun T _ => domain_compact A T a) ne
    (fun T => objective s α n (D T)) (fun T _ => (objective_cont s α n (D T)).continuousOn)

end Oct.Motion.Tilt
