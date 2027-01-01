import BridgeLimit
import BridgeNeighbour
import BridgePatch
/-! Variation of one or two end sites in full interior charts with all exterior points fixed. -/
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


variable {M J W : Type} [DecidableEq W] {T : Topology M J}
variable {A : Motion.Mesh W} {p : W → Site} {home : Option M ↪ Label A.faces}
variable {lift : Node M J → A.Pt} {O : Site} {t : ℝ} {len : M ⊕ J → ℝ}
variable {x y z : A.Pt} {u : ℝ → A.Pt} {a b : ℝ} {e f : M ⊕ J}

variable [Finite W] {a₀ b₀ c₀ : A.Pt}

def Admits (A : Motion.Mesh W) (p : W → Site) (x y : A.Pt) :=
  ∃ u, A.StraightEdge p x y u

namespace Admits

omit [Finite W] in
theorem self (inside : A.Interior x) : Admits A p x x := by
  refine ⟨fun _ => x,rfl,rfl,continuousOn_const,?_,fun _ _ => inside⟩
  intro s hs
  unfold Motion.mix
  module

theorem both (g : Admits A p x y) (hp : Positive A.faces (dev p)) :
    ∀ᶠ w : Site × Site in 𝓝 (A.coords p x,A.coords p y),
      ∀ X Y, A.Lift p x w.1 X → A.Lift p y w.2 Y →
        A.oct p X Y ≤ N (w.1 - w.2) := by
  obtain ⟨u,k⟩ := g
  let F (w : Site × Site) := (p,w)
  have c : Continuous F := continuous_const.prodMk continuous_id
  exact (c.tendsto (A.coords p x,A.coords p y)).eventually (A.lift_edge p hp k)

theorem one (g : Admits A p x y) (hp : Positive A.faces (dev p)) :
    ∀ᶠ w : Site in 𝓝 (A.coords p x),
      ∀ X, A.Lift p x w X → A.oct p X y ≤ N (w - A.coords p y) := by
  have c : Continuous (fun w : Site => (w,A.coords p y)) :=
    continuous_id.prodMk continuous_const
  filter_upwards [(c.tendsto _).eventually (g.both hp)] with w h X hx
  exact h _ _ hx ⟨fun _ e => e,fun _ e => e,rfl⟩

theorem centre (inside : A.Interior x) (hp : Positive A.faces (dev p)) :
    ∀ᶠ w : Site in 𝓝 (A.coords p x),
      ∃ X, A.Lift p x w X ∧ A.oct p X x ≤ N (w - A.coords p x) := by
  have c : Continuous (fun w : Site => (p,w)) := continuous_const.prodMk continuous_id
  filter_upwards [(c.tendsto _).eventually (A.lift_interior p hp inside),
    (self inside).one hp] with w chosen price
  obtain ⟨X,star,placed⟩ := chosen
  have lift : A.Lift p x w X := ⟨star,fun i e => (inside.1 i e).elim,placed⟩
  exact ⟨X,lift,price X lift⟩

open Collapse (part fixed)

theorem estimate (inside : A.Interior x) (near : A.Interior y)
    (link : Admits A p x y) (l : Admits A p x a₀)
    (r : Admits A p y b₀) (s : Admits A p y c₀)
    (hp : Positive A.faces (dev p)) (opt : Patch (A.oct p) x a₀ b₀ c₀ y) :
    ∀ᶠ w : Site × Site in 𝓝 (A.coords p x,A.coords p y),
      part (A.coords p x) (A.coords p a₀) (A.coords p b₀) (A.coords p c₀)
        (A.coords p x) (A.coords p y) ≤
      part (A.coords p x) (A.coords p a₀) (A.coords p b₀) (A.coords p c₀) w.1 w.2 := by
  let o := (A.coords p x,A.coords p y)
  have i := continuous_fst.tendsto o
  have j := continuous_snd.tendsto o
  filter_upwards [i.eventually (centre inside hp),j.eventually (centre near hp),
    link.both hp,i.eventually (l.one hp),j.eventually (r.one hp),j.eventually (s.one hp)]
    with w hx hy pq left right rest
  obtain ⟨X,lx,dx⟩ := hx
  obtain ⟨Y,ly,_⟩ := hy
  have pa := left X lx
  have qb := right Y ly
  have qc := rest Y ly
  have cost := pq X Y lx ly
  have chord (u v : A.Pt) : N (A.coords p u - A.coords p v) ≤ A.oct p u v :=
    (A.polygon.joined _ _ _).chord
  rw [A.oct_symm p X x] at dx
  unfold part
  rw [sub_self,show N 0=0 from by simp [N],N_sub_comm (A.coords p a₀) (A.coords p x),
    N_sub_comm (A.coords p b₀) (A.coords p y),N_sub_comm (A.coords p y) (A.coords p x),
    N_sub_comm (A.coords p c₀) (A.coords p y),N_sub_comm (A.coords p a₀) w.1,
    N_sub_comm (A.coords p b₀) w.2,N_sub_comm w.2 w.1,N_sub_comm (A.coords p c₀) w.2]
  linarith only [opt X Y,dx,pa,qb,qc,cost,chord x a₀,chord x y,chord y b₀,chord y c₀]

theorem fixed_pair (inside : A.Interior x) (near : A.Interior y)
    (link : Admits A p x y) (l : Admits A p x a₀)
    (r : Admits A p y b₀) (s : Admits A p y c₀)
    (hp : Positive A.faces (dev p)) (opt : Patch (A.oct p) x a₀ b₀ c₀ y) :
    fixed (A.coords p x) (A.coords p a₀) (A.coords p b₀) (A.coords p c₀) (A.coords p y) := by
  have h := estimate inside near link l r s hp opt
  obtain ⟨ε,he,hold⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε,he,fun u v hu hv => hold (y:=(u,v)) ?_⟩
  rw [Prod.dist_eq]
  exact max_lt ((Extremal.coord _ _).trans_lt hu) ((Extremal.coord _ _).trans_lt hv)

end Admits

end Oct.Bridge.Rooted
