import MotionSpokeReturn

/-! Linear calibrations for the octagonal metric. The envelope is
uniform over each entire face incident to a predecessor label of
the chosen smooth shortest route. -/

set_option autoImplicit false
noncomputable section
open Oct.Lattice Oct.Marked Oct.Smooth Filter
open scoped Topology
namespace Oct.Motion.Spoke

structure Norming (π : Form) (u : XY) : Prop where
  le : ∀ v, π v ≤ N v
  exact : π u = N u

theorem support (u : XY) : ∃ π : Form, Norming π u := by
  obtain ⟨i,eq⟩ := E_attain u
  let π : Form := { toFun := E i, map_add' := E_add i, map_smul' := E_smul i }
  rcases le_total 0 (E i u) with pos|neg
  · exact ⟨π,fun v => (le_abs_self _).trans (E_le i v),(abs_of_nonneg pos).symm.trans eq⟩
  · exact ⟨-π,fun v => (neg_le_abs _).trans (E_le i v),(abs_of_nonpos neg).symm.trans eq⟩

abbrev Pay (V : Type) := (V → XY) →ₗ[ℝ] ℝ

variable {V : Type} [DecidableEq V] {T : Mesh V} {p : V → XY}
    {a b z : V} {π : Form} {W : Pay V}

def segment (π : Form) (a z : V) : Pay V :=
  π.comp ({ toFun := fun q : V → XY => q z - q a
            map_add' := by intro x y; simp only [Pi.add_apply]; abel
            map_smul' := by intro t x; simp [smul_sub] } : (V → XY) →ₗ[ℝ] XY)

omit [DecidableEq V] in
theorem segment_apply (q : V → XY) : segment π a z q = π (q z - q a) := rfl

theorem lower {u : XY} (h : Norming π u) (q : V → XY) (x y : T.Pt) :
    π (T.coords q y - T.coords q x) ≤ T.oct q x y := by
  rw [T.oct_symm]
  exact (h.le _).trans (T.polygon.joined (Mesh.placement q) y x).chord

theorem Direct.oct {x y : T.Pt} (h : Direct p x y) :
    T.oct p x y ≤ N (T.coords p y - T.coords p x) := by
  obtain ⟨_,_,q⟩ := T.rho_attains 0 p x y
  rw [N_sub_comm]
  exact (Oct.Bridge.Rooted.transfer_route (π:=T.coords p) Plane.mk N (fun _ _ => rfl)
    (by simp [N]) N_smul q (Eq.symm h)).bound

theorem Direct.bound (h : Direct p (T.atLabel a) (T.atLabel z))
    (norm : Norming π (p z - p a)) :
    Tilt.base T p a z ≤ segment π a z p := by
  have k := h.oct
  rw [T.at_coords,T.at_coords,← norm.exact] at k
  exact k

def Envelope (T : Mesh V) (p : V → XY) (a b : V) (π : Form) (W : Pay V) :=
  ∀ᶠ q in 𝓝 p, ∀ i, T.between 0 p (T.atLabel i) (T.atLabel b) (T.atLabel a) →
    ∀ f : Face T.faces, i ∈ f.val → ∀ x ∈ panel T.faces f,
      W q ≤ π (T.coords q x - q a) + T.oct q x (T.atLabel b)

structure Certificate (T : Mesh V) (p : V → XY) (a b z : V) (π : Form) (W : Pay V) : Prop where
  diff : a ≠ z
  first : T.between 0 p (T.atLabel a) (T.atLabel b) (T.atLabel z)
  line : Direct p (T.atLabel a) (T.atLabel z)
  norm : Norming π (p z - p a)
  value : Tilt.base T p a b ≤ W p
  envelope : Envelope T p a b π W

theorem earlier_self (T : Mesh V) (p : V → XY) (a b : V) :
    T.between 0 p (T.atLabel a) (T.atLabel b) (T.atLabel a) := by
  have diag : T.rho 0 p (T.atLabel a) (T.atLabel a) = 0 :=
    le_antisymm (Route.nil (face:=panel T.faces) (dev:=T.smooth 0 p) _).bound
      (T.reaches _ _ _ _).nonneg
  unfold Mesh.between
  rw [diag,zero_add]

theorem Certificate.supports (h : Certificate T p a b z π W) :
    W p = Tilt.base T p a b ∧ ∀ᶠ q in 𝓝 p, W q ≤ Tilt.base T q a b := by
  obtain ⟨f,hf,ha⟩ := mem_vertices.mp (T.full a)
  have near : ∀ᶠ q in 𝓝 p, W q ≤ Tilt.base T q a b := by
    filter_upwards [h.envelope] with q bound
    have k := bound a (earlier_self T p a b) ⟨f,hf⟩ ha (T.atLabel a) (dirac_mem ha)
    simpa only [Tilt.base,T.at_coords,sub_self,map_zero,zero_add] using k
  exact ⟨le_antisymm near.self_of_nhds h.value,near⟩

theorem direct (ne : a ≠ b) (line : Direct p (T.atLabel a) (T.atLabel b)) :
    ∃ z π W, Certificate T p a b z π W := by
  obtain ⟨π,norm⟩ := support (p b - p a)
  refine ⟨b,π,segment π a b,ne,T.between_rev 0 p (earlier_self T p b a),
    line,norm,line.bound norm,?_⟩
  refine Eventually.of_forall fun q _ _ _ _ x _ => ?_
  have h := lower norm q x (T.atLabel b)
  rw [T.at_coords] at h
  rw [segment_apply,map_sub,map_sub]
  rw [map_sub] at h
  linarith

theorem prepend (az : a ≠ z)
    (jump : T.between 0 p (T.atLabel a) (T.atLabel b) (T.atLabel z))
    (line : Direct p (T.atLabel a) (T.atLabel z))
    (norm : Norming π (p z - p a))
    (tail : Tilt.base T p z b ≤ W p)
    (env : Envelope T p a b π (segment π a z + W)) :
    Certificate T p a b z π (segment π a z + W) :=
  ⟨az,jump,line,norm,(T.oct_triangle p _ (T.atLabel z) _).trans
    (add_le_add (line.bound norm) tail),env⟩

theorem keep (hp : Positive T.faces (Mesh.placement p))
    (jump : T.between 0 p (T.atLabel a) (T.atLabel b) (T.atLabel z))
    (tail : Envelope T p z b π W) : Envelope T p a b π (segment π a z + W) := by
  let S := T.surface 0 p hp
  filter_upwards [tail] with q h
  intro i hi f fi x hx
  have k := h i (S.on_extend hi jump).2 f fi x hx
  rw [LinearMap.add_apply,segment_apply,map_sub,map_sub]
  rw [map_sub] at k
  linarith

end Oct.Motion.Spoke
