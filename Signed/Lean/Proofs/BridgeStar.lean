import BridgeTrimArm
/-! Intrinsic minimality supplies all pairwise shortening tests at a contracted junction, including an exposed side. -/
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

open Collapse

namespace Limit

variable [Fintype M] [Fintype J] [Finite W]
  (h : Limit T A p home lift O t len)
include h


theorem chart (hx : ∀ i, x ≠ A.atLabel i) :
    ∃ U ∈ 𝓝 x, ∀ u ∈ U, ∀ v ∈ U,
      A.oct p u v = N (A.coords p u - A.coords p v) := by
  let pair (w : A.Pt × A.Pt) := (p,A.coords p w.1,A.coords p w.2)
  have step : Continuous pair := continuous_const.prodMk
    (((A.coords_cont p).comp continuous_fst).prodMk ((A.coords_cont p).comp continuous_snd))
  have area : {w : A.Pt × A.Pt | A.oct p w.1 w.2 =
      N (A.coords p w.1 - A.coords p w.2)} ∈ 𝓝 (x,x) := by
    have near := (step.tendsto (x,x)).eventually (A.near_star p h.pos x)
    have fst := (continuous_fst.tendsto (x,x)).eventually (A.star_near x)
    have snd := (continuous_snd.tendsto (x,x)).eventually (A.star_near x)
    filter_upwards [near,fst,snd] with w c l r
    exact c w.1 w.2 ⟨l,fun i h => (hx i h).elim,rfl⟩ r rfl
  obtain ⟨U,g,V,k,b⟩ := mem_nhds_prod_iff.mp area
  exact ⟨U ∩ V,inter_mem g k,fun u hu v hv => b (a:=(u,v)) ⟨hu.1,hv.2⟩⟩

theorem local_star (hx : Nonempty (h.fibres.Centres x)) :
    Nonempty (Collapse.Star t (h.fibres.code x)) := by
  obtain ⟨U,hu,dist⟩ := h.chart (h.nonmark hx)
  choose l pos clip using fun e : h.fibres.Arm x => h.reach e hu
  refine ⟨h.lo,h.hi,l,pos,?_⟩
  intro i j ne a b ha la hb lb
  obtain ⟨u,hu,vu,du,eq⟩ := clip i a ha la
  obtain ⟨v,hv,vv,dv,ev⟩ := clip j b hb lb
  have pair := (h.extract.pick (by simp) (h.arm j).1).pick
    (i:=i.val) (by simpa using (show i.val ≠ j.val from fun e => ne (Subtype.ext e))) (h.arm i).1
  obtain ⟨K,least,_,_⟩ := pair.finish
  have test := least.two_chords eq ev
  rw [du,dist u hu v hv,vu,vv,add_sub_add_left_eq_sub] at test
  rw [N_smul,Collapse.unit h.lo h.hi,abs_of_nonneg (sub_nonneg.mpr la),mul_one]
  linarith

omit h [Finite W] [DecidableEq W] in
private theorem classify {C : Type} {Z : Fibres M J C} {c : C}
    (leaf : Z.Leaves) (hx : Nonempty (Z.Centres c))
    (s : Collapse.Star t (Z.code c)) : Kind t (Z.starAt c) := by
  by_cases one : Fintype.card (Z.Centres c) ≤ 1
  · exact .inl (Fibres.triad leaf hx one s)
  · have deg := leaf.degree hx
    exact .inr (s.quad (by omega))

theorem limits (hx : Nonempty (h.fibres.Centres x)) :
    Kind t (h.fibres.starAt x) := by
  obtain ⟨s⟩ := h.local_star hx
  exact classify h.leaves hx s

theorem no_wall (hx : Nonempty (h.fibres.Centres x)) (n : Site)
    (wall : ∀ᶠ y in 𝓝 x, 0 ≤ dot n (A.coords p y - A.coords p x)) : n=0 := by
  apply Kind.no_wall h.lo h.hi (h.limits hx)
  rintro _ ⟨e,rfl⟩
  obtain ⟨l,hl,cut⟩ := h.reach e (U:={y | 0 ≤ dot n (A.coords p y - A.coords p x)}) wall
  obtain ⟨v,good,eq,_,_⟩ := cut l hl.le le_rfl
  change 0 ≤ dot n (A.coords p v - A.coords p x) at good
  rw [eq,add_sub_cancel_left] at good
  have ds (u : Site) : dot n (l • u) = l * dot n u := by simp [dot];ring
  rw [ds] at good
  exact nonneg_of_mul_nonneg_right good hl

end Limit

end Oct.Bridge.Rooted
