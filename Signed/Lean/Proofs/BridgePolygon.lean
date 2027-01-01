import BridgeIntrinsic
import MarkedViolation
import OctLatticeGap
/-! The actual intrinsic unit polygon. Bottlenecks are derived with all vertices retained, even for a proper mark subset. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.RealGeometry
open Oct.Lattice
open Oct.Marked
open scoped Classical

variable {I : Type} [DecidableEq I] {D : Complex I} {p : I → Plane}

theorem polygon_level (g : Polygon D) (U : UnitMesh D p)
    {i j : Label D} (h : i ≠ j) : MST.bottle (labelDist D p) i j = 1 := by
  refine le_antisymm ?_ (bottleneck_floor (fun _ _ ne => (U.intrinsic g ne).1) h)
  let P : I → Prop := fun v => ∀ a : Label D, a.val=v → MST.bottle (labelDist D p) i a ≤ 1
  have start : P i.val := by
    intro a ha
    rw [show a=i from Subtype.ext ha,MST.bottle_self]
    norm_num
  have step : ∀ f ∈ D, ∀ u ∈ f, ∀ v ∈ f, P u → P v := by
    intro f hf u hu v hv pu
    by_cases eq : u=v
    · exact eq ▸ pu
    intro a ha
    let b : Label D := ⟨u,in_vertices hf hu⟩
    apply (MST.bottle_tri (labelDist D p) i b a).trans
    refine max_le (pu b rfl) ?_
    have edge : link D b a := ⟨by rw [ha];exact eq, f,hf,hu,ha ▸ hv⟩
    have d := U.edge edge
    exact (MST.bottle_edge (show 0 ≤ labelDist D p b a by rw [d];norm_num)).trans d.le
  exact g.spread P step _ i.property _ j.property start j rfl

theorem polygon_price (g : Polygon D) (U : UnitMesh D p)
    {A : Finset (Label D)} (nonempty : A.Nonempty) :
    MST.price (Marked.wire D p id) A = (A.card:ℝ)-1 := by
  change MST.mass (MST.bottle (labelDist D p)) A = _
  rw [MST.mass_of_level (MST.bottle_ultra (g.label_symm p)) nonempty
    (fun _ _ _ _ ne => polygon_level g U ne),mul_one]

theorem polygon_prior (g : Polygon D) (U : UnitMesh D p)
    {l : List (Label D)} (hl : l.Nodup)
    (small : ¬ Violation D p id alpha (l.length-1)) :
    Prior (pathDist D p) (asPoint D) (labelDist D p) l := by
  refine ⟨g.travel p,hl,g.label_symm p,fun _ _ ne => (U.intrinsic g ne).1,?_⟩
  intro A hA
  have h := Finset.card_lt_card hA
  rw [List.toFinset_card_of_nodup hl] at h
  exact not_lt.mp (fun bad => small ⟨A,by omega,bad⟩)

variable {k : ℕ} {s t : ℝ} {f : Frame r s k} {x y : Tree ℝ}
variable {u v : Point D} {l m : List (Label D)}

theorem UnitPair.polygon (pair : UnitPair f t x y)
    (g : Polygon D) (U : UnitMesh D p)
    (left : Lifted f (pathDist D p) (asPoint D) x u l)
    (right : Lifted f (pathDist D p) (asPoint D) y v m)
    (trunk : 40*pathDist D p u v ≤ Bridge.wire f x y)
    (once : (l++m).Nodup)
    (minimal : length (unitDrawing f x y) ≤ markedS D p (l++m).toFinset)
    (smaller : ¬ Violation D p id alpha ((l++m).length-1)) :
    let A := (l++m).toFinset
    alpha * MST.price (Marked.wire D p id) A < markedS D p A ∨
    (markedS D p A = alpha * MST.price (Marked.wire D p id) A ∧
      A.card=6 ∧ s=1 ∧ (k=6 ∨ k=7) ∧ Move (orient k) ∧
      Same ((unitDrawing f x y).map (align k (unitPoint (f.atIdx x.start)))) six) := by
  have prior := polygon_prior g U once smaller
  have cost : markedS D p (l++m).toFinset = length (unitDrawing f x y) :=
    le_antisymm (intrinsic_network left right prior.travel trunk) minimal
  have ne : (l++m).toFinset.Nonempty := by
    rw [←Finset.card_pos,List.toFinset_card_of_nodup once,List.length_append,left.size,right.size]
    exact Nat.add_pos_left x.count_pos _
  dsimp only
  rw [cost,polygon_price g U ne]
  rcases pair.six_or_strict left right prior trunk with h|⟨n,hs,hk,vv,move,wit⟩
  · exact .inl h
  · refine .inr ⟨?_,n,hs,hk,move,wit⟩
    rw [n,vv]
    norm_num [mul_comm]

end Oct.Bridge.RealGeometry
