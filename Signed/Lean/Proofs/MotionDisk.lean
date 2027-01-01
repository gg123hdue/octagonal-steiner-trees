import MotionInterlace
import MotionRigidity

/-! The rank theorem applied to a concrete positive barycentric polygon.
The comparison is the actual finite face metric of the smooth norm G n;
the shape of the moving tree is the signed rooted trivalent data. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Oct.MST
open scoped Topology
namespace Oct.Motion

theorem smooth_gauge (n : ℕ) : Gauge (G n) :=
  ⟨G_nn n, fun c hc z => (G_smul n c z).trans (by rw [abs_of_pos hc]), G_add_le n⟩

namespace Mesh.Cycle
variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V} (c : T.Cycle)

def code : V ≃ Fin (Fintype.card V) :=
  Equiv.ofBijective (fun i => ⟨c.r i,c.bound i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => c.inj (congrArg Fin.val h),by simp⟩)

def order (root : V) (i : ℕ) : V :=
  if h : i < Fintype.card V then c.code.symm ⟨i,h⟩ else root

theorem order_eq (root : V) {i : ℕ} (hi : i < Fintype.card V) :
    c.r (c.order root i) = i := by
  rw [order, dite_eq_left hi]
  exact congrArg Fin.val (c.code.apply_symm_apply ⟨i,hi⟩)

theorem order_surj (root i : V) : c.order root (c.r i) = i :=
  c.inj (c.order_eq root (c.bound i))

omit [Fintype V] in
theorem straight (n : ℕ) (p : V → XY) (hp : Positive T.faces (placement p))
    (x y : V) (h : x ≠ y) (a : bottle (T.delta n p) x y = T.delta n p x y) :
    G n (p x - p y) = T.delta n p x y := by
  let s := T.surface n p hp
  have hs := s.straight_of_clear (s.inj.ne h) (s.clear_if_active a)
  change G n (T.coords p (T.atLabel x) - T.coords p (T.atLabel y)) = _ at hs
  rw [T.at_coords,T.at_coords] at hs
  exact hs

def survey (root : V) (n : ℕ) (p : V → XY)
    (hp : Positive T.faces (placement p)) : Survey V p where
  order := c.order root
  covers i := ⟨c.r i,c.bound i,c.order_surj root i⟩
  inject i hi j hj h := (c.order_eq root hi).symm.trans
    ((congrArg c.r h).trans (c.order_eq root hj))
  G := G n
  d := T.delta n
  gauge := smooth_gauge n
  nonneg _ _ := (T.reaches n p _ _).nonneg
  pos i j h := (T.surface n p hp).pos (T.at_inj.ne h)
  near := T.delta_cont n p
  symmetric := Filter.Eventually.of_forall fun q _ _ => (T.reaches n q _ _).comm
  lower := Filter.Eventually.of_forall fun q i j => by
    have h := T.rho_lower n q (T.atLabel i) (T.atLabel j)
    rwa [T.at_coords,T.at_coords] at h
  straight := straight n p hp
  round a i d j ai id' dj bound h k := by
    have e₁ := c.order_eq root (ai.trans (id'.trans (dj.trans bound)))
    have e₂ := c.order_eq root (id'.trans (dj.trans bound))
    have e₃ := c.order_eq root (dj.trans bound)
    have e₄ := c.order_eq root bound
    exact (c.no_interlace n p hp (e₁.trans_lt (ai.trans_eq e₂.symm))
      (e₂.trans_lt (id'.trans_eq e₃.symm)) (e₃.trans_lt (dj.trans_eq e₄.symm)) h k).elim

end Mesh.Cycle

namespace Layout
variable {M J K : Type} [Fintype M] [Fintype J] [Fintype K]
  [DecidableEq M] [DecidableEq K]

/-- Transfer at a specified numbering of the old polygon. -/
theorem disk (z : Layout M J K) {T : Mesh (Labels M K)} (c : T.Cycle)
    (base : c.r (.inl none) = 0) (n : ℕ) (hp : Positive T.faces (Mesh.placement z.p))
    (U : Set (Tree.Parameters M J)) (α ε : ℝ)
    (D : (Labels M K → XY) → ℝ) (S : Finset (Labels M K × Labels M K))
    (hu : U ∈ 𝓝 (z.l,z.s)) (ha : 0 ≤ α) (he : 0 ≤ ε)
    (hd : z.Extra (c.survey (.inl none) n z.p hp) U D S)
    (ht : z.AvoidsCut (c.survey (.inl none) n z.p hp) S)
    (hm : z.LocalMax (c.survey (.inl none) n z.p hp) U α ε D)
    (hmk : 2 ≤ Fintype.card M) :
    z.Rigid (c.survey (.inl none) n z.p hp) := by
  apply z.rigidity _ _ _ _ _ _ hu ha he hd ht hm hmk
  change c.order (.inl none) 0 ∈ marked M K
  rw [← base, c.order_surj]
  exact Finset.mem_image.mpr ⟨none,Finset.mem_univ _,rfl⟩

end Layout
end Oct.Motion
