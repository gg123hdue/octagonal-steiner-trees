import BridgeOutcome
import OctLatticeInstalled
/-! The unrestricted alternative on a minimizing unit disk, in the original input coordinates, with the full labelled network recovered up to permutation. -/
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

theorem Installed.final (h : Installed P A p home lift O U a b) :
    Verdict T A p O P.t P.len := by
  rcases Developed.installed h with s|⟨eq,n,_,_,_,model⟩
  · exact .inl s
  rw [← Fintype.card_congr home,Fintype.card_option] at n
  exact .inr ⟨eq,n,h.pair.rigid (Developed.registered h).located O model⟩

/-- No cyclic order, turn budget, bounded cardinality, comparison drawing,
pressure or force decomposition is required as extra input. -/
theorem Source.six_or_strict (h : Source T A p home lift O t len) :
    Verdict T A p O t len := by
  obtain ⟨F,move,P,U,a,b,et,el,k⟩ := h.install
  have alt := k.final
  rw [et,el] at alt
  exact Verdict.restore move alt

theorem Source.inequality (h : Source T A p home lift O t len) :
    alpha * plain A.faces Finset.univ p ≤ cost A.faces Finset.univ p :=
  h.six_or_strict.elim (fun strict => strict.le) (fun equality => equality.1.ge)

theorem Source.equality (h : Source T A p home lift O t len)
    (upper : cost A.faces Finset.univ p ≤ alpha * plain A.faces Finset.univ p) :
    Fintype.card M + 1 = 6 ∧ Rigid T (fun i => O+T.nodePoint t len i) :=
  (Or.resolve_left h.six_or_strict (not_lt.mpr upper)).2

end Oct.Bridge.Rooted
