import BridgeLay
import BridgeTurn
import BridgePolygon
/-! The re-rooted drawing is the original list of lifted edges. Intrinsic endpoints, charges and labels survive arbitrary cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open RealGeometry (unitPoint Lifted UnitPair unitDrawing length)

variable {M J X I : Type} {T : Topology M J} {P : Pose T}
variable {s : ℝ} {k : ℕ} {f : Frame r s k} {name : Option M → Disk.Idx}
variable {a b : Limb M J} {d : X → X → ℝ} {site : I → X}
variable {home : Option M → I} {lift : Node M J → X}

structure Backed (P : Pose T) (d : X → X → ℝ) (site : I → X)
    (home : Option M → I) (lift : Node M J → X) : Prop where
  travel : Marked.Travel d
  labels : ∀ i, lift (leaf i) = site (home i)
  rod : ∀ e, d (lift (T.parent e)) (lift (some e)) ≤ P.len e

theorem Backed.charge (h : Backed P d site home lift)
    {e : M ⊕ J} {x y : Node M J} (ac : Across T e x y) :
    40*d (lift x) (lift y) ≤ oct r ((P.point y).minus (P.point x)) := by
  rw [P.cost ac]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases ac with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [h.travel.sym];exact h.rod _
  · exact h.rod _

theorem Backed.limb (h : Backed P d site home lift) (fit : P.Located f name)
    {z : Node M J} (track : Track T P.ink z a) :
    Lifted f d site (P.draw name a) (lift a.root) (a.marks.map home) := by
  induction track with
  | @tip e i _ _ =>
    rw [Limb.root,h.labels]
    exact .tip _ _ _
  | @fork e j l v _ _ _ left right il iv =>
    rw [Pose.draw,Limb.marks,List.map_append,Limb.root]
    refine .fork _ _ _ _ il iv ?_ ?_
    · rw [P.root fit]
      exact h.charge left.link.rev
    · rw [P.root fit]
      exact h.charge right.link.rev

theorem Pose.weight (fit : P.Located f name) {z : Node M J} (track : Track T P.ink z a) :
    Tree.paid r ((P.draw name a).rods f) = 40*(a.edges.map P.len).sum := by
  induction track with
  | @tip e i _ _ => simp [Pose.draw,Tree.rods,Tree.paid,Limb.edges]
  | @fork e j l v _ _ _ left right il iv =>
    rw [Pose.draw,RealGeometry.paid_fork,il,iv,P.root fit,P.root fit,
      P.cost left.link.rev,P.cost right.link.rev,Limb.edges]
    simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    ring

variable [Fintype M] [Fintype J]

theorem Glued.actual_cost (q : Glued T P.ink a b) (fit : P.Located f name) :
    length (unitDrawing f (P.draw name a) (P.draw name b)) = ∑ e, P.len e := by
  have split := RealGeometry.unit_cost f (P.draw name a) (P.draw name b)
  rw [RealGeometry.total_split,P.weight fit q.left,P.weight fit q.right,Bridge.wire,
    P.root fit,P.root fit,P.cost q.left.link] at split
  have permutation := (q.edges.map P.len).sum_eq
  simp [Limb.full,Limb.all] at permutation
  rw [Fintype.sum_sum_type]
  linarith only [permutation,split]

theorem Glued.backed (q : Glued T P.ink a b) (fit : P.Located f name)
    (h : Backed P d site home lift) :
    Lifted f d site (P.draw name a) (lift a.root) (a.marks.map home) ∧
    Lifted f d site (P.draw name b) (lift b.root) (b.marks.map home) ∧
    40*d (lift a.root) (lift b.root) ≤ Bridge.wire f (P.draw name a) (P.draw name b) := by
  refine ⟨h.limb fit q.left,h.limb fit q.right,?_⟩
  rw [Bridge.wire,P.root fit,P.root fit]
  exact h.charge q.left.link

theorem Glued.pair (q : Glued T P.ink a b) (fit : P.Located f name)
    (anchor : a.root=P.pivot) (cherry : a.marks.length=2)
    (many : 3 ≤ Fintype.card M) {t : ℝ}
    (mode : Parameters r s t k)
    (edge : Boundary r t k (P.draw name a) (P.draw name b)) :
    UnitPair f t (P.draw name a) (P.draw name b) := by
  have pos : P.sign a.root = true := by rw [anchor,P.top]
  have neg : P.sign b.root = false := by rw [P.sign_opposite q.left.link,pos];rfl
  have n := q.card
  refine ⟨mode,?_,?_,?_,?_,?_,?_,edge⟩
  · rw [←pos]
    exact P.pure_tree fit q.left
  · rw [←neg]
    exact P.pure_tree fit q.right
  · rw [P.count,cherry]
  · rw [P.count];omega
  · rw [P.colour,P.colour,q.same]
  · refine ⟨P.amount a.key,P.pos _,?_⟩
    rw [P.root fit,P.root fit,P.vector q.left.link,pos,P.colour]
    rfl

theorem Glued.distinct (q : Glued T P.ink a b) (inj : Function.Injective home) :
    (a.marks.map home++b.marks.map home).Nodup := by
  rw [←List.map_append]
  exact (q.marks.symm.nodup (Finset.nodup_toList _)).map inj

theorem Glued.mapped [DecidableEq I] (q : Glued T P.ink a b) (home : Option M → I) :
    (a.marks.map home++b.marks.map home).toFinset=Finset.univ.image home := by
  rw [←List.map_append]
  ext i
  simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,Finset.mem_univ,true_and]
  simp only [q.marks.mem_iff,Finset.mem_toList,Finset.mem_univ,true_and]

theorem choose (T : Topology M J) (many : 3 ≤ Fintype.card M)
    (len : M ⊕ J → ℝ) (pos : ∀ e, 0 < len e) (t : ℝ) (mode : t=0 ∨ t=1)
    (ref : Bool) (base : Node M J → V) :
    ∃ (P : Pose T) (a b : Limb M J), P.t=t ∧ P.ref=ref ∧ P.translate=base P.pivot ∧ P.len=len ∧
      Glued T P.ink a b ∧ a.root=P.pivot ∧ a.marks.length=2 ∧ 2 ≤ b.marks.length := by
  obtain ⟨x,y,h,fst,snd⟩ := at_cherry T (palette t ref) many
  exact ⟨⟨x.root,t,mode,ref,base x.root,len,pos⟩,x,y,rfl,rfl,rfl,rfl,h,rfl,fst,snd⟩

open Oct.Marked
open scoped Classical

/-- The genuine intrinsic inequality and rigidity alternative for a
re-rooted pure winner. The only global minimality hypotheses are the
strictly smaller mark prior and optimality of the full network. -/
theorem Glued.polygon {W : Type} [DecidableEq W] {D : Complex W} {p : W → Plane}
    {home : Option M → Label D} {lift : Node M J → Point D}
    (q : Glued T P.ink a b) (fit : P.Located f name)
    (anchor : a.root=P.pivot) (cherry : a.marks.length=2)
    (many : 3 ≤ Fintype.card M) {t : ℝ}
    (mode : Parameters r s t k)
    (edge : Boundary r t k (P.draw name a) (P.draw name b))
    (g : Polygon D) (U : UnitMesh D p)
    (back : Backed P (pathDist D p) (asPoint D) home lift)
    (inj : Function.Injective home)
    (minimal : (∑ e, P.len e) ≤ markedS D p (Finset.univ.image home))
    (smaller : ¬ Violation D p id alpha (Fintype.card M)) :
    let A := Finset.univ.image home
    let z := unitPoint (f.atIdx (P.draw name a).start)
    let D' := unitDrawing f (P.draw name a) (P.draw name b)
    alpha * MST.price (Marked.wire D p id) A < markedS D p A ∨
    (markedS D p A = alpha * MST.price (Marked.wire D p id) A ∧
      A.card=6 ∧ s=1 ∧ (k=6 ∨ k=7) ∧ Move (RealGeometry.orient k) ∧
      RealGeometry.Same (D'.map (RealGeometry.align k z)) RealGeometry.six) := by
  obtain ⟨left,right,trunk⟩ := q.backed fit back
  have pair := q.pair fit anchor cherry many mode edge
  have n : (a.marks.map home++b.marks.map home).length=Fintype.card M+1 := by
    rw [List.length_append,List.length_map,List.length_map,q.card]
  dsimp only
  rw [←q.mapped home]
  refine pair.polygon g U left right trunk (q.distinct inj) ?_ ?_
  · rw [q.actual_cost fit,q.mapped home]
    exact minimal
  · rw [n,Nat.add_sub_cancel]
    exact smaller

end Oct.Bridge.Rooted
