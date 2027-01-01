import BridgeCutDistance
/-! Uniform exclusion of every descendant arm from a fixed ball about a split point along any approaching family. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray XY)
open Oct.Marked Oct.Smooth
open Oct.Extremal (dev cost plain plain_ultra)
open Oct.Arbor (anchors)
open scoped Classical


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m n : Option M}
  {u v w : Limb M J}

variable {V : Type} [DecidableEq V] {A : Motion.Mesh V} {a : Option M ↪ V}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}

open Filter _root_.Topology
open Finset

theorem Limb.continuous_inside (u : Limb M J) : Continuous (fun l => u.inside l) := by
  let d := u.edges
  change Continuous (fun l : M ⊕ J → ℝ => (d.map l).sum)
  clear_value d
  induction d with
  | nil => exact continuous_const
  | cons i r ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (continuous_apply _).add ih

variable [Fintype V]

theorem cutPrice_cont (A : Motion.Mesh V) (a : Option M ↪ V) (S : Finset (Option M)) :
    Continuous (fun p => cutPrice A p a S) := by
  have cont : Continuous (fun p => plain A.faces (S.image (A.idx ∘ a)) p) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact MST.price_limit
      (d:=labelDist A.faces (dev p)) (D:=fun q => labelDist A.faces (dev q))
      (fun i j => A.oct_symm p (asPoint _ i) (asPoint _ j))
      (fun q i j => A.oct_symm q (asPoint _ i) (asPoint _ j))
      (fun i j => A.oct_limit tendsto_id tendsto_const_nhds tendsto_const_nhds)
      (S.image (A.idx ∘ a))
  exact continuous_const.mul cont

variable [Fintype M] [Fintype J] {s : FixedState M J A}

omit [Fintype M] [Fintype J] in
theorem standOff_cont (A : Motion.Mesh V) (a : Option M ↪ V)
    (m : Option M) (u : Limb M J) :
    Continuous (fun s : FixedState M J A => standOff A s.1 a m u s.2.1.1) :=
  ((cutPrice_cont A a _).comp continuous_fst).sub
    (u.continuous_inside.comp (continuous_fst.comp (continuous_fst.comp continuous_snd)))

def AvoidBall (T : Topology M J) (A : Motion.Mesh V) (s : FixedState M J A)
    (x : Node M J) (u : Limb M J) (b : ℝ) :=
  ∀ e ∈ u.edges, ∀ z, Rods.segment T A s.1 s.2.2 e z → b < A.oct s.1 (s.2.2 x) z

theorem stays_far (h : s ∈ states T A a)
    (level : 1 ≤ alpha * plain A.faces (anchors A a) s.1)
    (b : Glued T τ u w) (outside : m ∈ w.owners)
    (touch : touches A s.1 s.2.2 m w.root)
    {r : ℝ} (small : r < s.2.1.1 u.key) :
    ∀ᶠ y in 𝓝 s, y ∈ states T A a → AvoidBall T A y w.root u r := by
  have lim := (standOff_cont A a m u).tendsto s
  have close : Tendsto (fun y : FixedState M J A => A.oct y.1 (y.2.2 w.root) (y.2.2 (leaf m)))
      (𝓝 s) (𝓝 (A.oct s.1 (s.2.2 w.root) (s.2.2 (leaf m)))) :=
    A.oct_limit continuous_fst.continuousAt (fixed_oct_sites tendsto_id _)
      (fixed_oct_sites tendsto_id _)
  have both := lim.sub close
  unfold touches at touch
  simp only [h.stand_exact level b outside touch,touch,sub_zero] at both
  filter_upwards [both.eventually (lt_mem_nhds small)] with y gap paid e he z hz
  have bound := paid.stand_off b.left he hz m
  have tri := A.oct_triangle y.1 z (y.2.2 w.root) (y.2.2 (leaf m))
  rw [A.oct_symm y.1 z (y.2.2 w.root)] at tri
  change r < standOff A y.1 a m u y.2.1.1 -
    A.oct y.1 (y.2.2 w.root) (y.2.2 (leaf m)) at gap
  linarith only [bound,tri,gap]

theorem Pivot.stays (h : s ∈ states T A a)
    (level : 1 ≤ alpha * plain A.faces (anchors A a) s.1)
    (k : Pivot T τ (touches A s.1 s.2.2 m) m e j u v w)
    {r : ℝ} (left : r < s.2.1.1 u.key) (right : r < s.2.1.1 v.key) :
    ∀ᶠ y in 𝓝 s, y ∈ states T A a →
      AvoidBall T A y (joint j) u r ∧ AvoidBall T A y (joint j) v r := by
  have l : m ∈ (Limb.fork u.key j v w).owners :=
    Limb.in_owners.mpr (List.mem_append_right _ k.outside)
  have b : m ∈ (Limb.fork v.key j w u).owners :=
    Limb.in_owners.mpr (List.mem_append_left _ k.outside)
  filter_upwards [stays_far h level k.glued.shift_left l k.centre left,
    stays_far h level k.glued.shift_right b k.centre right] with y a b good
  exact ⟨a good,b good⟩

end Oct.Bridge.Rooted
