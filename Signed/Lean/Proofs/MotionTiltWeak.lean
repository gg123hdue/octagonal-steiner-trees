import MotionTiltTransfer
import MotionTiltUnit

/-! The small-cardinality fixed-tree reduction allows a weak limiting
triangulation. A nearby compatible change of triangulation suffices.
The first objective and the tie-break are both retained exactly. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Lattice Oct.Bridge.Rooted Oct.Arbor Filter
open Oct.Extremal (dev plain)
open scoped Topology
namespace Oct.Motion.Tilt

variable {M J K : Type} [DecidableEq M] [DecidableEq K]
    [Fintype M] [Fintype J] [Fintype K]
    {T : Mesh (Labels M K)} {A : Tree M J} {D : Reward T} {d : ℝ}

def SelectedIn.weak
    (f : SelectedIn A (chosen M K) T D d (states A T (chosen M K))) :
    Selected A (chosen M K) T D d where
  path := f.path
  limit := f.limit
  tends := f.tends
  admissible := f.admissible
  exact_price := f.exact_price
  attained := f.attained
  eventually_best := by
    filter_upwards [f.eventually_best] with n h
    refine ⟨h.1,?_⟩
    rintro q ⟨s,l,Y,hq⟩
    exact h.2 (q,(l,s),Y) hq

set_option maxHeartbeats 1200000 in
theorem unit_maximum_retile (A : Tree M J) {S : Set (Mesh (Labels M K))}
    (D : ∀ T : Mesh (Labels M K), Reward T) (d : ℝ)
    (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5)
    (ok : Compatible D)
    (ref : ∃ T ∈ S, ∃ p ∈ equal A T (chosen M K) (marked M K) Oct.alpha, (D T).goal p = d)
    (upper : ∀ T ∈ S, ∀ p ∈ equal A T (chosen M K) (marked M K) Oct.alpha, (D T).goal p ≤ d)
    (good : ∀ T ∈ S, ∀ w ∈ states A T (chosen M K),
      Oct.alpha * price (base T w.1) (marked M K) = 1 → (D T).goal w.1 = d →
      ∃ U ∈ S, Positive U.faces (dev w.1) ∧ (∀ i, sqLen (w.1 i) < 4) ∧
        (∀ᶠ q in 𝓝 w.1, Valid T.faces (dev q) → Thread T.faces U.faces q))
    (support : ∀ T ∈ S, ∀ n (z : Layout M J K), z.T = A →
      Positive T.faces (dev z.p) → z.FixedBonus T n ((D T).smooth n)) :
    ∃ T ∈ S, ∃ p ∈ equal A T (chosen M K) (marked M K) Oct.alpha,
      (D T).goal p = d ∧ IsEmpty K ∧
      ∃ (U : Mesh (Labels M K)) (t : ℝ) (l : M ⊕ J → ℝ) (Y : Tree.Node M J → U.Pt),
        (t = 0 ∨ t = 1) ∧ Frozen A U (chosen M K) p t l Y ∧
        Positive U.faces (dev p) ∧ base U p = base T p ∧
        UnitMesh U.faces (dev ((Oct.alpha * (Fintype.card M : ℝ)) • p)) ∧
        Positive U.faces (dev ((Oct.alpha * (Fintype.card M : ℝ)) • p)) := by
  obtain ⟨R,hR,x,⟨⟨s,l,Y,old⟩,fee⟩,goal⟩ := ref
  obtain ⟨B,hB,f,top⟩ := global_select A (chosen M K) (S:=S) D d
    (fun T => states A T (chosen M K)) (fun T _ => states_compact _ _ _)
    (fun _ _ => Set.Subset.rfl) ⟨R,hR,(x,(l,s),Y),old,fee,goal⟩
    (fun T hT y hy level => upper T hT y.1 ⟨⟨y.2.1.2,y.2.1.1,y.2.2,hy⟩,level⟩)
  obtain ⟨T,hT,hpos,hslack,hnear⟩ := good B hB f.limit f.admissible f.exact_price.2 f.attained
  obtain ⟨r,eq,_⟩ := change_mesh (T:=B) (U:=T)
    (X:=fun E => states A E (chosen M K)) (D:=D) (A:=A) (a:=chosen M K)
    f top hT (states_compact A T (chosen M K)) Set.Subset.rfl ok
    (nearby_states (T:=B) (U:=T) (w:=f.limit) (A:=A) (a:=chosen M K) hpos hnear)
  let g := r.weak
  have geq : g.limit.1 = f.limit.1 := eq
  have pos : Positive T.faces (dev g.limit.1) := by rw [geq]; exact hpos
  have slack : ∀ i, sqLen (g.limit.1 i) < 4 := by rw [geq]; exact hslack
  have high : 1 ≤ Oct.alpha * plain T.faces (anchors T (chosen M K)) g.limit.1 := by
    rw [anchors,plain_eq]
    exact g.exact_price.2.ge
  have clear := g.admissible.clear_six small pos high
  obtain ⟨empty,pure,U,rank⟩ := g.ranked many pos clear slack (support T hT)
  have positive := rank.mono fun _ h => h.positive
  have tiles := rank.mono fun _ h => h.retiled
  have factor : 0 < (Oct.alpha * (Fintype.card M : ℝ))⁻¹ :=
    inv_pos.mpr (mul_pos alpha_pos (by exact_mod_cast (by omega : 0 < Fintype.card M)))
  obtain ⟨hp,unit,scaled⟩ := U.unit_limit along_id g.tends.fst_nhds g.level_limit factor
    (rank.mono fun _ h => h.cells) positive
  rw [inv_inv] at unit scaled
  obtain ⟨Y,frozen⟩ := transport_limit g.tends (g.eventually_best.mono fun _ h => h.1) tiles positive
  exact ⟨T,hT,g.limit.1,g.exact_price,g.attained,empty,U,_,_,Y,pure,frozen,hp,
    same_base_limit g.tends.fst_nhds tiles,unit,scaled⟩

end Oct.Motion.Tilt
