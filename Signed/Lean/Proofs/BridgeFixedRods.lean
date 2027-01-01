import BridgeFixedClean
/-! Incidences of rods for the fixed signed topology, including separation at common ends. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice Oct.Marked Oct.Smooth
open Oct.Motion (XY)
open Oct.Extremal (dev cost)
open scoped Classical
open Filter _root_.Topology

variable {M J V : Type} [DecidableEq V]
variable {A : Motion.Tree M J} {T : Motion.Mesh V} {a : Option M ↪ V}
variable {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {lift : Node M J → T.Pt}

open Oct.Motion (ray ray_transverse stationary_fork)
namespace Rods
variable {e f : M ⊕ J} {v : Node M J} {u : ℝ → T.Pt} {t : ℝ}

def endAt (A : Motion.Tree M J) (e : M ⊕ J) (v : Node M J) : Prop :=
  v = A.parent e ∨ v = some e

def share (A : Motion.Tree M J) (e f : M ⊕ J) : Prop :=
  ∃ v, endAt A e v ∧ endAt A f v

theorem next_colour (h : some e = A.parent f) : A.colour e ≠ A.colour f := by
  obtain ⟨z,rfl⟩ := A.outgoing.surjective f
  rcases z with _|⟨j,b⟩
  · simp [Motion.Tree.parent] at h
  have eq : e = .inr j := by simpa [Motion.Tree.parent] using h
  subst e
  exact A.before j b

theorem side_colour (ne : e ≠ f) (h : A.parent e = A.parent f) :
    A.colour e ≠ A.colour f := by
  obtain ⟨x,rfl⟩ := A.outgoing.surjective e
  obtain ⟨y,rfl⟩ := A.outgoing.surjective f
  rcases x with _|⟨j,b⟩ <;> rcases y with _|⟨k,c⟩
  · exact (ne rfl).elim
  · simp [Motion.Tree.parent] at h
  · simp [Motion.Tree.parent] at h
  have eq : j = k := by simpa [Motion.Tree.parent] using h
  subst k
  cases b <;> cases c
  · exact (ne rfl).elim
  · exact Ne.symm (A.after j)
  · exact A.after j
  · exact (ne rfl).elim

theorem common_colour (ne : e ≠ f) (q : share A e f) :
    A.colour e ≠ A.colour f := by
  obtain ⟨v,h,k⟩ := q
  rcases h with rfl|rfl <;> rcases k with a|a
  · exact side_colour ne a
  · exact Ne.symm (next_colour a.symm)
  · exact next_colour a
  · exact (ne (Option.some.inj a)).elim

theorem along (h : Fixed A T a p s l lift) (hv : endAt A e v)
    (k : T.StraightEdge p (lift (A.parent e)) (lift (some e)) u)
    (full : 0 < l e) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c : ℝ, c ≠ 0 ∧ c • ray s (A.colour e) = T.coords p (u t) - T.coords p (lift v) := by
  have d := h.diff e
  change _ = (A.sgn e * l e) • ray s (A.colour e) at d
  have nz := mul_ne_zero (A.sgn_ne_zero e) full.ne'
  rw [k.line t ⟨ht.1.le,ht.2.le⟩]
  rcases hv with rfl | rfl
  · refine ⟨t * (A.sgn e * l e),mul_ne_zero ht.1.ne' nz,?_⟩
    rw [←smul_smul,←d,Motion.mix]
    module
  · refine ⟨(t-1) * (A.sgn e * l e),mul_ne_zero (sub_ne_zero.mpr ht.2.ne) nz,?_⟩
    rw [←smul_smul,←d,Motion.mix]
    module

theorem avoid_ends (h : Fixed A T a p s l lift) (hv : endAt A e v)
    (k : T.StraightEdge p (lift (A.parent e)) (lift (some e)) u)
    (full : 0 < l e) (ht : t ∈ Set.Ioo (0:ℝ) 1) : u t ≠ lift v := by
  obtain ⟨c,nz,eq⟩ := along h hv k full ht
  intro bad
  rw [bad,sub_self] at eq
  exact nz ((smul_eq_zero.mp eq).resolve_right (Motion.ray_ne_zero _ _))

theorem avoid_pair (h : Fixed A T a p s l lift) (lo : 0 ≤ s) (hi : s ≤ 1)
    (ne : e ≠ f) (q : share A e f)
    (full : ∀ e, 0 < l e)
    {r : ℝ → T.Pt} {w : ℝ}
    (left : T.StraightEdge p (lift (A.parent e)) (lift (some e)) u)
    (right : T.StraightEdge p (lift (A.parent f)) (lift (some f)) r)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1) : u t ≠ r w := by
  have det := ray_transverse lo hi _ _ (common_colour ne q)
  obtain ⟨v,ve,vf⟩ := q
  obtain ⟨c,nz,x⟩ := along h ve left (full e) ht
  obtain ⟨d,_,y⟩ := along h vf right (full f) hw
  intro bad
  rw [bad] at x
  have zero := stationary_fork det x y
  exact nz ((smul_eq_zero.mp (x.trans zero)).resolve_right (Motion.ray_ne_zero _ _))

def segment (A : Motion.Tree M J) (T : Motion.Mesh V) (p : V → XY)
    (lift : Node M J → T.Pt) (e : M ⊕ J) (z : T.Pt) : Prop :=
  T.oct p (lift (A.parent e)) z + T.oct p z (lift (some e)) ≤
    T.oct p (lift (A.parent e)) (lift (some e))

structure Apart (A : Motion.Tree M J) (T : Motion.Mesh V)
    (p : V → XY) (lift : Node M J → T.Pt) : Prop where
  inject : Function.Injective lift
  nodes : ∀ e v, segment A T p lift e (lift v) → endAt A e v
  separated : ∀ e f, e ≠ f → ∀ z, segment A T p lift e z → segment A T p lift f z → share A e f

variable [Finite V]

theorem pass (k : T.StraightEdge p (lift (A.parent e)) (lift (some e)) u)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) : segment A T p lift e (u t) := by
  have good : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have w : Strand T p (lift (A.parent e)) (lift (some e)) u :=
    ⟨k.start,k.finish,k.cont,k.line⟩
  unfold segment
  rw [w.left good,w.right good]
  exact le_of_eq (by ring)

theorem Apart.embedded (sep : Apart A T p lift) (h : Fixed A T a p s l lift)
    (lo : 0 ≤ s) (hi : s ≤ 1) (full : ∀ e, 0 < l e)
    {γ : M ⊕ J → ℝ → T.Pt}
    (straight : ∀ e, T.StraightEdge p (lift (A.parent e)) (lift (some e)) (γ e)) :
    Embedded A lift γ := by
  refine ⟨sep.inject,?_,?_⟩
  · intro e t ht v eq
    have m := pass (straight e) ht
    rw [eq] at m
    exact avoid_ends h (sep.nodes e v m) (straight e) (full e) ht eq
  · intro e f ne t w ht hw eq
    have m := pass (straight e) ht
    rw [eq] at m
    have key := sep.separated e f ne _ m (pass (straight f) hw)
    exact avoid_pair h lo hi ne key full (straight e) (straight f) ht hw eq

end Rods

end Oct.Bridge.Rooted
