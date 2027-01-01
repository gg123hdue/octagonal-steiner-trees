import BridgeFixed
import OctSample
/-! A single strictly convex calibration tests all norm costs, even before contraction of zero distances. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice Oct.Marked Oct.Smooth
open Oct.Motion (XY)
open Oct.Extremal (dev cost)
open scoped Classical
open Filter _root_.Topology

variable {M J V : Type} [DecidableEq V]
variable {A : Motion.Tree M J} {T : Motion.Mesh V} {a : Option M ↪ V}
variable {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {lift : Node M J → T.Pt}

section Transfer
variable {X E F : Type*} [PseudoMetricSpace E] {π : X → XY} {C : F → Set X}
  {x y : X} {b : List F} {c : ℝ}

theorem carry_equality {u v : XY} (tight : G 0 (u+v) = G 0 u + G 0 v)
    (H : XY → ℝ) (zero : H 0 = 0)
    (hom : ∀ t z, H (t • z) = |(t:ℝ)| * H z) :
    H (u+v) = H u + H v := by
  by_cases ez : u = 0
  · simp [ez,zero]
  by_cases ez' : v = 0
  · simp [ez',zero]
  have hu := G_pos 0 ez
  have hv := G_pos 0 ez'
  have eq := Motion.strict_equality 0 hu hv rfl rfl tight
  let d := (G 0 u)⁻¹ • u
  have e1 : u = G 0 u • d := (smul_inv_smul₀ hu.ne' _).symm
  have e2 : v = G 0 v • d := by unfold d;rw [eq,smul_inv_smul₀ hv.ne']
  rw [e1,e2,←add_smul,hom (G 0 u + G 0 v) d,hom (G 0 u) d,hom (G 0 v) d,
    abs_of_pos hu,abs_of_pos hv,abs_of_pos (add_pos hu hv)]
  ring

theorem transfer_route (φ : XY → E) (H : XY → ℝ)
    (rep : ∀ u v, dist (φ u) (φ v) = H (u-v))
    (zero : H 0 = 0) (hom : ∀ t z, H (t • z) = |(t:ℝ)| * H z)
    (path : Route C (fun x => Rounded.ofPlane 0 ⟨π x⟩) x y b c)
    (tight : c = G 0 (π x-π y)) : Route C (φ ∘ π) x y b (H (π x-π y)) := by
  induction path with
  | nil x =>
    rw [sub_self,zero]
    exact .nil x
  | @step x z y b c i hx hz tail ih =>
    change G 0 (π x-π z) + c = _ at tight
    have lower : G 0 (π z-π y) ≤ c := tail.chord
    have bound := G_add_le 0 (π x-π z) (π z-π y)
    rw [sub_add_sub_cancel] at bound
    have exactTail : c = G 0 (π z-π y) := by linarith only [bound,lower,tight]
    have d : G 0 ((π x-π z)+(π z-π y)) = G 0 (π x-π z)+G 0 (π z-π y) := by
      rw [sub_add_sub_cancel,←tight,exactTail]
    have h := carry_equality d H zero hom
    rw [sub_add_sub_cancel] at h
    rw [h,← rep]
    exact .step i hx hz (ih exactTail)

end Transfer

theorem Fixed.tight (h : Fixed A T a p s l lift) (e : M ⊕ J) :
    T.rho 0 p (lift (A.parent e)) (lift (some e)) =
      G 0 (T.coords p (lift (A.parent e))-T.coords p (lift (some e))) := by
  rw [Rounded.G_sub_comm,h.diff,h.chord]

theorem Fixed.path (h : Fixed A T a p s l lift) (e : M ⊕ J) :
    ∃ b : List (Face T.faces), b.Nodup ∧
      Route (panel T.faces) (develop T.faces (dev p)) (lift (A.parent e)) (lift (some e)) b
        (N (A.diff s l e)) ∧
      ∀ j, Route (panel T.faces) (T.smooth j p) (lift (A.parent e)) (lift (some e)) b
        (G j (A.diff s l e)) := by
  obtain ⟨b,nd,r₀⟩ := T.rho_attains 0 p (lift (A.parent e)) (lift (some e))
  refine ⟨b,nd,?_,?_⟩
  · rw [←h.diff,N_sub_comm]
    exact transfer_route (π:=T.coords p) Plane.mk N (fun _ _ => rfl)
      (by simp [N]) N_smul r₀ (h.tight e)
  · intro j
    rw [←h.diff,Rounded.G_sub_comm]
    exact transfer_route (π:=T.coords p) (fun x => Rounded.ofPlane j ⟨x⟩) (G j)
      (fun _ _ => rfl) (G_zero j) (G_smul j) r₀ (h.tight e)

theorem Fixed.oct (h : Fixed A T a p s l lift) (e : M ⊕ J) :
    T.oct p (lift (A.parent e)) (lift (some e)) = N (A.diff s l e) := by
  obtain ⟨_,_,r,_⟩ := h.path e
  apply le_antisymm r.bound
  rw [←h.diff,N_sub_comm]
  exact (T.polygon.joined _ _ _).chord

theorem Fixed.smooth (h : Fixed A T a p s l lift) (j : ℕ) (e : M ⊕ J) :
    T.rho j p (lift (A.parent e)) (lift (some e)) = G j (A.diff s l e) := by
  obtain ⟨_,_,_,r⟩ := h.path e
  apply le_antisymm (r j).bound
  rw [←h.diff,Rounded.G_sub_comm]
  exact T.rho_lower _ _ _ _

variable [Fintype M] [Fintype J]

theorem Frozen.distance (h : Frozen A T a p s l lift) (e : M ⊕ J) :
    T.oct p (lift (A.parent e)) (lift (some e)) = l e := by
  rw [h.toFixed.oct]
  change N ((A.sgn e * l e) • Motion.ray s (A.colour e)) = _
  have ab : |A.sgn e|=1 := by
    nlinarith [A.unit e,sq_abs (A.sgn e),abs_nonneg (A.sgn e)]
  rw [N_smul,Motion.ray_unit h.lo h.hi,abs_mul,abs_of_nonneg (h.nonneg _),ab,mul_one,one_mul]

theorem Frozen.bill (h : Frozen A T a p s l lift) :
    weight (T.oct p) (A.net lift) = 1 := by
  rw [A.net_weight,←h.one]
  exact Finset.sum_congr rfl fun e _ => h.distance e

theorem Frozen.cost_le (h : Frozen A T a p s l lift) :
    cost T.faces (Arbor.anchors T a) p ≤ 1 := by
  rw [←Arbor.home_eq,←h.one]
  refine A.cost_le lift (T.polygon.travel (dev p)) _ ?_ l (fun e => (h.distance e).le)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hi
  exact ⟨_,h.toFixed.placed b⟩

end Oct.Bridge.Rooted
