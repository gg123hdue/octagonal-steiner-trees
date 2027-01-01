import BridgeSelect
import BridgeNative
import BridgeEmbedding
/-! Returning from the certificate to the actual unrectified edge list and terminal labels. -/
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


variable {M J W : Type} [DecidableEq W] [Fintype W] {T : Topology M J}
variable [DecidableEq M] [DecidableEq J] [Fintype M] [Fintype J]
variable {A : Motion.Mesh W} {p : W → V} {home : Option M ≃ Label A.faces}
variable {lift : Node M J → A.Pt} {a b : Limb M J} {P : Pose T}
variable {U : Developed A.faces (dev p)} {O : V} {t : ℝ} {len : M ⊕ J → ℝ}

/-- Both the ratio alternative and the rigidity refer to the input disk
and the original unsigned network. The numerator is the unrestricted
infimum over finite intrinsic networks, not the finite checker's score. -/
def Verdict (T : Topology M J) (A : Motion.Mesh W) (p : W → V)
    (O : V) (t : ℝ) (len : M ⊕ J → ℝ) : Prop :=
  alpha * plain A.faces Finset.univ p < cost A.faces Finset.univ p ∨
  (cost A.faces Finset.univ p = alpha * plain A.faces Finset.univ p ∧
    Fintype.card M + 1 = 6 ∧ Rigid T (fun i => O + T.nodePoint t len i))

omit [DecidableEq M] [DecidableEq J] [Fintype W] in
theorem Verdict.restore {F : V → V} (move : Move F) {O' : V}
    (h : Verdict T A (F ∘ p) O' t len) : Verdict T A p O t len := by
  unfold Verdict at *
  rw [Rotate.length move A.polygon,Rotate.price move A.polygon] at h
  rcases h with s|⟨eq,n,v,G,g,s⟩
  · exact .inl s
  refine .inr ⟨eq,n,v + G O' - G O,G,g,?_⟩
  have same : (fun i => v + G (O' + T.nodePoint t len i)) =
      fun i => v + G O' - G O + G (O + T.nodePoint t len i) := by
    funext i
    rw [g.add_eq,g.add_eq];abel
  rwa [← same]

theorem Installed.verdict (h : Installed P A p home lift O U a b)
    (order : TripodOrder T P.ink (serial U home))
    (limit : Fintype.card M ≤ 7 ∨ Short P U home a b) :
    Verdict T A p O P.t P.len := by
  have w := h.winner order
  have alt : alpha * plain A.faces Finset.univ p < cost A.faces Finset.univ p ∨
      (cost A.faces Finset.univ p = alpha * plain A.faces Finset.univ p ∧
        RigidSix P U home a b) := by
    rcases limit with small|short
    · exact w.eight small
    · exact w.six_or_strict short
  rcases alt with s|⟨eq,n,_,_,_,model⟩
  · exact .inl s
  rw [← Fintype.card_congr home,Fintype.card_option] at n
  exact .inr ⟨eq,n,h.pair.rigid w.seated.located O model⟩

/-- The inputs still needed from disk topology are precisely the
oriented tripod order and, above eight marks, the short-turn criterion.
Positive-edge embeddedness and finite face subdivision are conclusions. -/
theorem Source.reduction (h : Source T A p home lift O t len) :
    ∃ F : V → V, Move F ∧ ∃ (P : Pose T) (U : Developed A.faces (dev (F ∘ p)))
      (a b : Limb M J) (γ : M ⊕ J → ℝ → A.Pt), P.t=t ∧ P.len=len ∧
      Installed P A (F ∘ p) home lift (F O) U a b ∧ Embedded T lift γ ∧
      (∀ e, A.StraightEdge (F ∘ p) (lift (T.parent e)) (lift (some e)) (γ e)) ∧
      (∀ e, ∃ L, Split (γ e) 0 1 L) ∧
      (TripodOrder T P.ink (serial U home) →
        (Fintype.card M ≤ 7 ∨ Short P U home a b) → Verdict T A p O t len) := by
  obtain ⟨F,move,P,U,a,b,et,el,r⟩ := h.install
  obtain ⟨γ,embedded,straight,split⟩ := r.regular.pieces r.minimal
  refine ⟨F,move,P,U,a,b,γ,et,el,r,embedded,straight,split,?_⟩
  intro order limit
  have alt := r.verdict order limit
  rw [et,el] at alt
  exact Verdict.restore move alt

end Oct.Bridge.Rooted
