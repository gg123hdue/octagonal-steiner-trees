import BridgeStation
/-! The real marked S/M alternative for positive unit polygons with a pure optimizing tree and a short-turn walk. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked
open RealGeometry (unitPoint unitDrawing length)
open scoped Classical

variable {M J W : Type} [DecidableEq W] {T : Topology M J} {P : Pose T}
variable {D : Complex W} {p : W → Plane} {U : Developed D p}
variable {a b : Limb M J} {home : Option M ≃ Label D} {O : V} {lift : Node M J → Point D}
variable [DecidableEq M] [DecidableEq J] [Fintype M] [Fintype J]

def tariff (P : Pose T) := (∑ e, P.len e) / (Fintype.card M:ℝ)

omit [DecidableEq M] [DecidableEq J] in
theorem tariff_positive (P : Pose T) (many : 3 ≤ Fintype.card M) : 0 < tariff P := by
  have pm : 0 < Fintype.card M := by omega
  have : Nonempty M := Fintype.card_pos_iff.mp pm
  have den : (0:ℝ) < Fintype.card M := by exact_mod_cast pm
  exact div_pos (Finset.sum_pos (fun i _ => P.positive i) Finset.univ_nonempty) den

omit [DecidableEq M] [DecidableEq J] in
theorem tariff_cost (P : Pose T) (many : 3 ≤ Fintype.card M) (home : Option M ≃ Label D) :
    (∑ e, P.len e)=Pressure.aim (Label D) (tariff P) := by
  have pm : 0 < Fintype.card M := by omega
  have den : (0:ℝ) < Fintype.card M := by exact_mod_cast pm
  rw [Pressure.aim,←Fintype.card_congr home,Fintype.card_option,Nat.add_sub_cancel,
     tariff,div_mul_cancel₀ _ den.ne']

omit [DecidableEq M] [DecidableEq J] [Fintype J] in
theorem all_marks (home : Option M ≃ Label D) : Finset.univ.image home=Finset.univ := by
  ext i
  simp only [Finset.mem_image,Finset.mem_univ,true_and,iff_true]
  exact home.surjective i

def RigidSix (P : Pose T) (U : Developed D p) (home : Option M ≃ Label D)
    (a b : Limb M J) : Prop :=
  let x := P.draw (names U home) a
  let y := P.draw (names U home) b
  let z := unitPoint ((grid U).atIdx x.start)
  let k := U.chart.run
  Fintype.card (Label D)=6 ∧ U.chart.s=1 ∧ (k=6 ∨ k=7) ∧ Move (RealGeometry.orient k) ∧
    RealGeometry.Same ((unitDrawing (grid U) x y).map (RealGeometry.align k z)) RealGeometry.six

/-- Remaining analytic and topological input. All incidence, intrinsic
arc costs, signed rays, initial sectors and the smaller threshold tests
are derived from these data. -/
structure Winner (P : Pose T) (U : Developed D p) (home : Option M ≃ Label D)
    (a b : Limb M J) (lift : Node M J → Point D) (O : V) : Prop where
  polygon : Polygon D
  unit : UnitMesh D p
  pos : Positive D p
  many : 3 ≤ Fintype.card M
  pair : Glued T P.ink a b
  anchor : a.root=P.pivot
  cherry : a.marks.length=2
  mirror : P.ref=U.chart.reversed
  offset : P.translate = reflect P.ref (O-placed D p U.anchor)
  world : LiftedWorld P D p lift O
  labels : ∀ i, lift (leaf i) = asPoint D (home i)
  intrinsic : ∀ e, pathDist D p (lift (T.parent e)) (lift (some e)) ≤ P.len e
  minimal : (∑ e, P.len e) ≤ markedS D p Finset.univ
  smaller : ¬ Violation D p id alpha (Fintype.card M)
  local_min : Pressure.Local (arms T) (address home) (P.world O) (labelDist D p) (tariff P)
  order : TripodOrder T P.ink (serial U home)
  first : ∃ i l, a.marks++b.marks=i::l ∧ U.rim.key 1=home i

namespace Winner

omit [DecidableEq M] [DecidableEq J] in
theorem walk (h : Winner P U home a b lift O) : Ordered U home a b := by
  obtain ⟨i,l,eq,first⟩ := h.first
  exact Ordered.from_tripods h.pair h.order ⟨l,eq⟩ first

omit [DecidableEq M] [DecidableEq J] in
theorem backing (h : Winner P U home a b lift O) :
    Backed P (pathDist D p) (asPoint D) home lift :=
  ⟨h.polygon.travel _,h.labels,h.intrinsic⟩

omit [DecidableEq M] [DecidableEq J] in
theorem seated (h : Winner P U home a b lift O) : Registered P U home O :=
  h.world.register h.backing h.mirror h.offset

omit [DecidableEq M] [DecidableEq J] in
theorem price (h : Winner P U home a b lift O) :
    MST.price (Marked.wire D p id) Finset.univ = Fintype.card M := by
  have : Nonempty (Label D) := ⟨home none⟩
  rw [RealGeometry.polygon_price h.polygon h.unit Finset.univ_nonempty,
    Finset.card_univ,←Fintype.card_congr home,Fintype.card_option,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_right]

theorem six_or_strict (h : Winner P U home a b lift O) (short : Short P U home a b) :
    alpha * MST.price (Marked.wire D p id) Finset.univ < markedS D p Finset.univ ∨
    (markedS D p Finset.univ = alpha * MST.price (Marked.wire D p id) Finset.univ ∧
      RigidSix P U home a b) := by
  have many := h.many
  by_cases cheap : (∑ e, P.len e) ≤ alpha * (Fintype.card M:ℝ)
  · have den : (0:ℝ) < Fintype.card M :=
      by exact_mod_cast (show 0<Fintype.card M by omega)
    have hb : tariff P ≤ alpha := (div_le_iff₀ den).mpr cheap
    obtain ⟨j,start⟩ := station_exists T (by omega)
    obtain ⟨t,mode,edge⟩ := h.world.boundary h.backing h.polygon h.unit h.pos h.seated
      h.pair h.anchor h.walk short start h.local_min (tariff_positive P many) hb
      (tariff_cost P many home)
    have alt := h.pair.polygon h.seated.located h.anchor h.cherry many mode edge
      h.polygon h.unit h.backing home.injective
      (by rw [all_marks];exact h.minimal) h.smaller
    dsimp only at alt
    rw [all_marks,Finset.card_univ] at alt
    exact alt
  · left
    rw [h.price]
    exact (lt_of_not_ge cheap).trans_le h.minimal

theorem eight (h : Winner P U home a b lift O) (small : Fintype.card M ≤ 7) :
    alpha * MST.price (Marked.wire D p id) Finset.univ < markedS D p Finset.univ ∨
    (markedS D p Finset.univ = alpha * MST.price (Marked.wire D p id) Finset.univ ∧
      RigidSix P U home a b) := by
  apply h.six_or_strict
  obtain ⟨hl,hr,hc⟩ := h.seated.split h.pair h.anchor
  apply short_turns hl hr hc
  rw [P.count,P.count,h.pair.card]
  omega

end Winner

end Oct.Bridge.Rooted
