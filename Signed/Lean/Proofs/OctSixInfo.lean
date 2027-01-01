import OctGuardBan

/-! Separation of marked fibres at a fixed signed tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType.Barrier
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

open Oct.Lattice (N)

structure SixInfo {M J V : Type} [Fintype M] [Fintype J] [DecidableEq V]
    (A : Tree M J) (T : Mesh V) (a : Option M ↪ V) (p : V → XY)
    (s : ℝ) (l : M ⊕ J → ℝ) (Y : Node M J → T.Pt) : Prop
    extends Separate A T a p s l Y where
  size : Fintype.card M = 5
  pure : s = 0 ∨ s = 1
  positive : ∀ e, 0 < l e
  rigid : Rigid A (A.nodePoint s (factor M • l))
  level_all : ∀ i j, i ≠ j → MST.bottle (base T p) (a i) (a j) = (factor M)⁻¹
  intrinsic : ∀ i j, N (p (a i) - p (a j)) = (factor M)⁻¹ →
    base T p (a i) (a j) = (factor M)⁻¹

variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

variable [Fintype M] [Fintype J] [Fintype V]

theorem six_info (z : Separate A T a p s l Y) (many : 2 ≤ Fintype.card M)
    (small : Fintype.card M ≤ 5) : SixInfo A T a p s l Y := by
  obtain ⟨W,dw,fw,U,b,q,Z,_,f,site,h,dist,bott,_,_,_⟩ := z.freeze many
  obtain ⟨size,pure,positive,rigid,_,level⟩ := fixed_six many small f h
  refine ⟨z,size,pure,positive,rigid,?_,?_⟩
  · intro i j ne
    have k := bott i j
    rw [bott_idx,bott_idx] at k
    exact k.trans (level i j ne)
  · intro i j touch
    have low : N (p (a i) - p (a j)) ≤ base T p (a i) (a j) := by
      have e := (T.polygon.joined (Mesh.placement p)
        (T.atLabel (a i)) (T.atLabel (a j))).chord
      change N (T.coords p _ - T.coords p _) ≤ _ at e
      rwa [T.at_coords,T.at_coords] at e
    rw [touch] at low
    have high := exact_contact many small f h i j (by rw [site,site];exact touch)
    exact le_antisymm ((dist i j).trans_eq high) low

end Oct.FixedType.Barrier