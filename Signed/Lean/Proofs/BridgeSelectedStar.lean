import BridgeSelected
/-! Interior stars for the chosen network, with no global unsplittability assumption. -/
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
variable {A : Motion.Mesh W} {p : W → Site} {names : Option M ↪ W}
variable {lift : Node M J → A.Pt} {t : ℝ} {len : M ⊕ J → ℝ}
variable {x y z : A.Pt} {u : ℝ → A.Pt} {a b : ℝ} {e f : M ⊕ J}

open Collapse
open Oct.Arbor (anchors)

namespace Selected

variable [Fintype M] [Fintype J] [Finite W]
  (h : Selected T A p names lift t len)
include h

omit [Finite W] in
theorem radial (e : h.fibres.Arm x) :
    A.coords p (h.far x e) - A.coords p x =
      len e.val • axis t (h.fibres.code x e) := by
  have q := h.drawing.directed e.val
  change A.coords p (h.fibres.dst e.val) - A.coords p (h.fibres.src e.val) =
    len e.val • axis t (h.fibres.forward e.val,h.fibres.T.colour e.val) at q
  rcases e.property with ⟨a,b⟩|⟨a,b⟩
  · rw [far,ite_eq_left a,Fibres.code,ite_eq_left a]
    rwa [a] at q
  · rw [far,ite_eq_right b,Fibres.code,ite_eq_right b,← neg_sub]
    rw [a] at q
    rw [q,axis,axis,signed_flip,smul_neg]

theorem arc (e : h.fibres.Arm x) : ∃ u, Strand A p x (h.far x e) u := by
  obtain ⟨u,g⟩ := h.arm_path e.val
  rcases e.property with ⟨a,b⟩|⟨a,b⟩
  · rw [far,ite_eq_left a]
    rw [a] at g
    exact ⟨u,g⟩
  · rw [far,ite_eq_right b]
    rw [a] at g
    exact ⟨_,g.reverse⟩

theorem reach (e : h.fibres.Arm x) {U : Set A.Pt} (near : U ∈ 𝓝 x) :
    ∃ l : ℝ, 0 < l ∧ ∀ a, 0 ≤ a → a ≤ l →
      ∃ v ∈ U, A.coords p v = A.coords p x + a • axis t (h.fibres.code x e) ∧
        A.oct p x v = a ∧ A.oct p x v + A.oct p v (h.far x e) = A.oct p x (h.far x e) := by
  obtain ⟨_,_,pos,price⟩ := h.arm e
  obtain ⟨u,g⟩ := h.arc e
  have cont := g.cont 0 ⟨le_rfl,zero_le_one⟩
  have ne : U ∈ 𝓝 (u 0) := by rwa [g.start]
  have inc := eventually_nhdsWithin_iff.mp (cont.eventually (show ∀ᶠ z in 𝓝 (u 0), z ∈ U from ne))
  obtain ⟨δ,hδ,good⟩ := Metric.eventually_nhds_iff.mp inc
  let k := min (δ/2) 1
  refine ⟨k*len e.val,mul_pos (lt_min (half_pos hδ) zero_lt_one) pos,?_⟩
  intro a lo hi
  let r := a/len e.val
  have up : r ≤ k := (div_le_iff₀ pos).mpr hi
  have rr : r ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg lo pos.le,up.trans (min_le_right _ _)⟩
  have small : dist r 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg rr.1]
    exact (up.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have step : r * len e.val = a := div_mul_cancel₀ _ pos.ne'
  refine ⟨u r,good small rr,?_,?_,?_⟩
  · rw [g.line r rr,Motion.mix,← step,←smul_smul,← h.radial]
    module
  · rw [g.left rr,price,step]
  · rw [g.left rr,g.right rr];ring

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


theorem centre (hx : Nonempty (h.fibres.Centres x)) : A.Interior x := by
  by_contra out
  obtain ⟨n,ne,s⟩ := limit_wall (h.nonmark hx) out h.pos
  exact ne (h.no_wall hx n s)

theorem junction (j : J) : A.Interior (lift (joint j)) := h.centre ⟨⟨j,rfl⟩⟩

omit [Finite W] in
theorem endpoint (link : Joins h.bonds e x y) (i : W)
    (on : A.oct p x (A.atLabel i) + A.oct p (A.atLabel i) y = A.oct p x y) :
    A.atLabel i = x ∨ A.atLabel i = y := by
  have clean := h.toFrozen.clean_rods h.pos h.level e i
  rcases link with eq|eq <;> rw [bonds,h.src,h.dst] at eq
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact clean.imp_right fun k => k.resolve_right (not_lt.mpr on.le)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [A.oct_symm p _ (A.atLabel i),A.oct_symm p (A.atLabel i) (lift (T.parent e)),add_comm,
        A.oct_symm p _ (lift (T.parent e))] at on
    exact Or.symm (clean.imp_right fun k => k.resolve_right (not_lt.mpr on.le))

theorem avoid (link : Joins h.bonds e x y) (path : Strand A p x y u)
    (pos : 0 < A.oct p x y) (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (i : W) : u s ≠ A.atLabel i := by
  intro eq
  have m : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have on : A.oct p x (A.atLabel i) + A.oct p (A.atLabel i) y = A.oct p x y := by
    rw [← eq,path.left m,path.right m]
    ring
  rcases h.endpoint link i on with a|a
  · have k := path.left m
    rw [eq,a,show A.oct p x x=0 from (A.polygon.travel _).refl _] at k
    exact (mul_pos hs.1 pos).ne k
  · have k := path.right m
    rw [eq,a,show A.oct p y y=0 from (A.polygon.travel _).refl _] at k
    exact (mul_pos (sub_pos.mpr hs.2) pos).ne k

theorem actual (link : Joins h.bonds e x y)
    (ends : A.Interior x ∨ A.Interior y) (path : Strand A p x y u) :
    A.StraightEdge p x y u := by
  by_cases same : x=y
  · subst y
    have inner := ends.elim id id
    refine ⟨path.start,path.finish,path.cont,path.line,?_⟩
    intro s hs
    have eq := path.left (a:=s) ⟨hs.1.le,hs.2.le⟩
    rw [show A.oct p x x=0 from (A.polygon.travel _).refl _,mul_zero] at eq
    rwa [←(A.polygon.dist_zero h.pos _ _).mp eq]
  exact limit_clear path (h.avoid link path (h.metric _ _ same)) ends h.pos

theorem toward (hx : Nonempty (h.fibres.Centres x)) (e : h.fibres.Arm x) :
    ∃ u, A.StraightEdge p x (h.far x e) u := by
  obtain ⟨u,k⟩ := h.arc e
  exact ⟨u,h.actual (h.arm e).1 (.inl (h.centre hx)) k⟩

end Selected

end Oct.Bridge.Rooted
