import BridgePerturb
import BridgeWinner
/-! From the genuine unsmoothed intrinsic minimum to the local pressure hypothesis, through arbitrary joint displacements. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked
open Oct.Extremal (dev cost plain)
open scoped Classical
open Filter _root_.Topology
open Oct.Motion (Mesh)

variable {M J W : Type} [DecidableEq W] {T : Topology M J}
variable {A : Motion.Mesh W} {p : W → V} {home : Option M ≃ Label A.faces}
variable {lift : Node M J → A.Pt} {z : Node M J → V}

def Optimum (A : Motion.Mesh W) (p : W → V) :=
  ∀ᶠ y in 𝓝 p, Positive A.faces (dev y) →
    cost A.faces Finset.univ p * plain A.faces Finset.univ y ≤
      plain A.faces Finset.univ p * cost A.faces Finset.univ y

theorem Optimum.of_valid
    (h : ∀ y, Valid A.faces (dev y) →
      cost A.faces Finset.univ p * plain A.faces Finset.univ y ≤
        plain A.faces Finset.univ p * cost A.faces Finset.univ y) : Optimum A p :=
  Eventually.of_forall (fun y hy => h y (hy.valid A.polygon))

variable [Fintype W]

theorem label_metric (A : Motion.Mesh W) (i j : Label A.faces) :
    Continuous (fun y => labelDist A.faces (dev y) i j) := by
  apply Extremal.lip (C:=2*(A.faces.card:ℝ)*2) (by positivity)
  intro x y
  rw [mul_assoc _ (2:ℝ) (dist x y)]
  exact A.polygon.perturb (p:=dev x) (p':=dev y) (fun k _ => Extremal.dev_le x y k)
    (asPoint A.faces i) (asPoint A.faces j)

variable [Fintype M] [Fintype J]

theorem Regular.stress (h : Regular T A p home lift z)
    {β : ℝ} (charge : β * plain A.faces Finset.univ p ≤ cost A.faces Finset.univ p)
    (positive : 0 < plain A.faces Finset.univ p) (best : Optimum A p) :
    Pressure.Local (arms T) (address home) z (labelDist A.faces (dev p)) β := by
  intro v
  let w := fun t : ℝ => z+t • v
  let y := fun t : ℝ => displaced A home (w t)
  have line : Tendsto w (𝓝[>] 0) (𝓝 z) :=
    (Motion.linear_path z v).mono_left nhdsWithin_le_nhds
  have nearby : Tendsto y (𝓝[>] 0) (𝓝 p) := by
    have c := (displaced_cont (J:=J) A home).tendsto z
    rw [h.centre] at c
    exact c.comp line
  refine ⟨fun t => labelDist A.faces (dev (y t)),?_,?_⟩
  · intro i j
    exact ((label_metric A i j).tendsto p).comp nearby
  · filter_upwards [line.eventually h.compete,nearby.eventually (A.positive_near p h.pos),
      nearby.eventually best] with t competitor legal estimate
    refine ⟨A.polygon.label_symm _,?_,?_⟩
    · intro i j
      change N (w t (address home j)-w t (address home i)) ≤ _
      rw [N_sub_comm]
      exact A.polygon.label_chord (dev (y t)) i j
    · change β * plain A.faces Finset.univ (y t) ≤ (arms T).cost (w t)
      apply le_trans _ competitor
      apply le_of_mul_le_mul_left _ positive
      have nn := Extremal.plain_nn A.polygon Finset.univ (y t)
      have bound := (mul_le_mul_of_nonneg_right charge nn).trans (estimate legal)
      calc
        _ = β * plain A.faces Finset.univ p * plain A.faces Finset.univ (y t) := by ring
        _ ≤ _ := bound

variable {P : Pose T} {O : V}

omit [Fintype W] in
theorem unit_price (A : Motion.Mesh W) (home : Option M ≃ Label A.faces)
    (U : UnitMesh A.faces (dev p)) :
    plain A.faces Finset.univ p = (Fintype.card M:ℝ) := by
  have : Nonempty (Label A.faces) := ⟨home none⟩
  change MST.price (Marked.wire A.faces (dev p) id) Finset.univ = _
  rw [RealGeometry.polygon_price A.polygon U Finset.univ_nonempty,
      Finset.card_univ,←Fintype.card_congr home,Fintype.card_option,Nat.cast_add,
      Nat.cast_one,add_sub_cancel_right]

theorem Regular.pressure (h : Regular T A p home lift (P.world O))
    (many : 3 ≤ Fintype.card M) (U : UnitMesh A.faces (dev p))
    (minimal : (∑ e, P.len e) ≤ cost A.faces Finset.univ p) (best : Optimum A p) :
    Pressure.Local (arms T) (address home) (P.world O) (labelDist A.faces (dev p)) (tariff P) := by
  have den : (0:ℝ)<Fintype.card M := by exact_mod_cast (show 0<Fintype.card M by omega)
  have price := unit_price A home U
  apply h.stress _ (by rw [price];exact den) best
  rw [price,tariff,div_mul_cancel₀ _ den.ne']
  exact minimal

theorem Regular.edge_bound (h : Regular T A p home lift (P.world O)) (e : M ⊕ J) :
    pathDist A.faces (dev p) (lift (T.parent e)) (lift (some e)) ≤ P.len e := by
  have lifted (x : Node M J) : A.Lift p (lift x) (P.world O x) (lift x) :=
    ⟨fun _ a => a,fun _ a => a,h.placed _⟩
  have steps := h.segments.self_of_nhds
  rw [h.centre] at steps
  have he := steps e _ _ (lifted _) (lifted _)
  rwa [P.measured] at he

theorem Regular.cost_equal (h : Regular T A p home lift (P.world O))
    (minimal : (∑ e, P.len e) ≤ cost A.faces Finset.univ p) :
    cost A.faces Finset.univ p = ∑ e, P.len e := by
  have hh := h.compete.self_of_nhds
  rw [h.centre,P.original_cost] at hh
  exact le_antisymm hh minimal

end Oct.Bridge.Rooted
