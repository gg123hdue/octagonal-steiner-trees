import OctUnfoldPlace

/-! Remove the final full-component hypothesis. A direct rerooting only
orders the unfolding. At the barrier the original abstract tree and every
original chord are present with their common normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace Oct.Unfold
open Oct.Marked Oct.Motion Oct.Motion.PlaneLift Oct.Lattice Oct.Lattice.Assembly
open Oct.Arbor Oct.Bridge.Rooted Oct.Extremal Oct.FixedType Oct.FixedType.Barrier Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {T : Mesh V} {a : Option M ↪ V} {q : V → Plane} {R : Tree M J}
  {t : ℝ} {l : M ⊕ J → ℝ} {U : Plane → T.Pt}
  {s : Finset Plane} {K L : Net} {P : List Plane} {w : Plane → Plane}
  {A : Skeleton M J} {f : Option M → Plane} {p : Tree.Node M J → Plane}

open Oct.Direct

theorem one_block [Nonempty J] (many : 2 ≤ s.card) (attain : Exact s)
    (live : Live s K) (leaves : Full s K) (m : 2 ≤ Fintype.card M)
    (distinct : Function.Injective f) (sites : univ.image f = s)
    (ord : Ordered A K f p) (r : R.outgoing = A.out) {F : XY → XY} (mv : Move F)
    (lo : 0 ≤ t) (hi : t ≤ 1)
    (point : ∀ i, F ((p i).pt - (p none).pt) =
      R.nodePoint t (N ∘ A.vec (Direct.coords p)) i) : Standard s K := by
  obtain ⟨j⟩ : Nonempty J := inferInstance
  obtain ⟨member,free⟩ := mem_sdiff.mp (ord.forks j)
  rw [sites] at free
  have span := orient live leaves many member free
  let c := (alpha * terminalPrice s)⁻¹
  have pos : 0 < alpha * terminalPrice s := mul_pos alpha_pos ((terminal_positive s).mpr many)
  have pc : 0 < c := inv_pos.mpr pos
  have lev : c * (alpha * terminalPrice s) = 1 := inv_mul_cancel₀ pos.ne'
  let w : Plane → Plane := fun x => ⟨c • F (x.pt - (p none).pt)⟩
  have sc (x y : Plane) : dist (w x) (w y) = c * dist x y := by
    rw [Plane.dist_def,Plane.dist_def]
    dsimp only [w]
    rw [← smul_sub,← mv.sub,sub_sub_sub_cancel_right,N_smul,abs_of_pos pc,mv.norm]
  let b := N ∘ A.vec (Direct.coords p)
  let l := c • b
  have pts (i : Tree.Node M J) : (w (p i)).pt = R.nodePoint t l i := by
    change c • F ((p i).pt - (p none).pt) = R.nodePoint t (c • b) i
    rw [point,scaled_node]
  have nn (e : M ⊕ J) : 0 ≤ l e := mul_nonneg pc.le (N_nonneg _)
  have one : ∑ e, l e = 1 := by
    have bill : ∑ e, b e = weight dist K := full_mass ord
    change ∑ e, c * b e = 1
    rw [← mul_sum,bill,live.primary,attain,lev]
  obtain ⟨_,_,rig⟩ := place ord r distinct sites live many span m pc sc pts lo hi nn one lev
  have exact_pose :
      (fun i => factor M • R.nodePoint t l i) =
      (fun i => (factor M * c) • F ((p i).pt - (p none).pt)) := by
    funext i
    rw [← pts]
    exact (mul_smul (factor M) c (F ((p i).pt - (p none).pt))).symm
  rw [exact_pose] at rig
  obtain ⟨B,name,cost⟩ := rigid_rods ord R r mv (mul_pos (factor_pos m) pc) rig
  exact Standard.single (name.trans sites) cost

theorem full_rule : FullRule := by
  intro s K many attain h leaves placement
  have six := attain.many many
  obtain ⟨f,A,p,inj,sites,ord,R,F,t,r,mv,lo,hi,eq⟩ := placement
  let : Nonempty (Fin (s.card-2)) := ⟨⟨0,by omega⟩⟩
  exact one_block many attain h.toLive leaves (by rw [Fintype.card_fin];omega)
    inj sites ord r mv lo hi eq

end Oct.Unfold

#print axioms Oct.Unfold.one_block
#print axioms Oct.Unfold.full_rule
