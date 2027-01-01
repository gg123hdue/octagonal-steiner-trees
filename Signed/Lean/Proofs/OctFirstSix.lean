import OctSeparation
import MotionDetect
import OctLatticePaper

/-! The minimal cardinality for attainment, in both the plane
network and finite-tree conventions. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Extremal Finset Filter
open scoped Topology Classical
namespace Oct.Motion.PlaneLift

variable {s : Finset Plane} {K : List (Plane × Plane)}

theorem margin_of_network {b : ℝ} (pos : Oct.alpha < b)
    (net : Network s K) (bad : weight dist K < b * terminalPrice s) :
    ∃ (V : Type) (_ : DecidableEq V) (D : Complex V) (B : Finset (Label D))
      (x : V → Vec), Polygon D ∧ Valid D (dev x) ∧ B.card = s.card ∧
        cost D B x < b * plain D B x := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp [terminalPrice,price] at bad
    exact ((travel.nonneg K).not_gt bad).elim
  obtain ⟨P,L,tree,sites,le⟩ := extract net ne
  let f : ↥s → Plane := Subtype.val
  let A := (univ : Finset ↥s).toList
  have all (i : ↥s) : i ∈ A := mem_toList.mpr (mem_univ i)
  have near := translated_leaves tree (f:=f) (fun i => sites _ i.property)
    Subtype.val_injective A all
  have limit : Tendsto (fun t : ℝ => (A.length:ℝ)*Lattice.N (t,t^2)+weight dist L)
      (𝓝[>] 0) (𝓝 (weight dist L)) := by
    simpa using (shift_cost.const_mul (A.length:ℝ)).add_const (weight dist L)
  obtain ⟨t,h,small⟩ := (near.and (limit.eventually (gt_mem_nhds (le.trans_lt bad)))).exists
  obtain ⟨z,hz⟩ := ne
  obtain ⟨D,p,m,W,g⟩ := h.lift ⟨z,hz⟩
  let x := fun i => (p i).pt
  let B := univ.image m
  have size : B.card = s.card := by
    unfold B
    rw [card_image_of_injective _ g.marks,card_univ,Fintype.card_coe]
  refine ⟨_,_,D,B,x,g.polygon,g.positive.valid g.polygon,size,?_⟩
  have eq : planeDist (shift t ∘ f) = planeDist f := funext (fun i => funext fun j =>
    shifted_dist t (f i) (f j))
  have lift := g.price univ
  rw [eq] at lift
  have upper := g.steiner_le univ
  rw [twig_weight] at upper
  exact (upper.trans_lt small).trans_le (mul_le_mul_of_nonneg_left lift (Oct.alpha_pos.trans pos).le)

end Oct.Motion.PlaneLift

namespace Oct.Margin
open Oct.Motion.PlaneLift
variable {m : ℕ}

theorem Gap.plane (h : Gap m) :
    ∃ b : ℝ, alpha < b ∧ ∀ s : Finset Plane, s.card ≤ m →
      b * terminalPrice s ≤ steiner dist s := by
  obtain ⟨b,hb,g⟩ := h
  refine ⟨b,hb,?_⟩
  intro s c
  obtain ⟨L,h⟩ := exists_network s
  apply le_csInf (show (netCosts dist s).Nonempty from ⟨_,L,h,rfl⟩)
  rintro w ⟨K,k,rfl⟩
  by_contra! lt
  obtain ⟨_,_,_,_,_,p,v,count,e⟩ := margin_of_network hb k lt
  exact (g p v (count.le.trans c)).not_gt e

theorem uniform_five :
    ∃ b : ℝ, (7+Real.sqrt 2)/10 < b ∧ ∀ s : Finset Plane, s.card ≤ 5 →
      b * terminalPrice s ≤ steiner dist s :=
  five.plane

theorem strict (s : Finset Plane) (two : 2 ≤ s.card) (small : s.card ≤ 5) :
    (7+Real.sqrt 2)/10 < steiner dist s / terminalPrice s := by
  obtain ⟨b,hb,g⟩ := uniform_five
  exact hb.trans_le ((le_div_iff₀ ((terminal_positive _).mpr two)).mpr (g s small))

theorem first_six :
    IsLeast {n : ℕ | ∃ s : Finset Plane, 2 ≤ s.card ∧ s.card=n ∧
      steiner dist s / terminalPrice s = (7+Real.sqrt 2)/10} 6 := by
  constructor
  · refine ⟨Six.terminals,by rw [Six.card];decide,Six.card,?_⟩
    rw [Six.price,Oct.six.2.2]
    ring
  · rintro n ⟨s,h,rfl,e⟩
    by_contra! k
    exact (strict s h (by omega)).ne' e

theorem gap_iff : Gap m ↔ m ≤ 5 := by
  constructor
  · intro h
    obtain ⟨b,hb,g⟩ := h.plane
    by_contra! no
    have d := g Six.terminals (by rw [Six.card];omega)
    rw [Six.price,Oct.six.2.2] at d
    change (7+Real.sqrt 2)/10 < b at hb
    linarith
  · intro h
    obtain ⟨b,hb,g⟩ := five
    exact ⟨b,hb,fun u v c => g u v (c.trans h)⟩

/-- Both tree lengths are defined here solely by minima over finite trees. -/
theorem finite_first_six :
    IsLeast {n : ℕ | ∃ s : Finset Plane, 2 ≤ s.card ∧ s.card=n ∧
      ∃ M S : ℝ, IsLeast {w | TreeCost dist s w} M ∧
        IsLeast {w | ∃ u : Finset Plane, s ⊆ u ∧ TreeCost dist u w} S ∧
        S/M=(7+Real.sqrt 2)/10} 6 := by
  obtain ⟨⟨p,c,e,d⟩,lt⟩ := first_six
  refine ⟨⟨p,c,e,_,_,terminal_minimum _,Lattice.plane_minimum _,d⟩,?_⟩
  rintro n ⟨s,h,rfl,M,S,f,g,k⟩
  rw [f.unique (terminal_minimum s),g.unique (Lattice.plane_minimum s)] at k
  exact lt ⟨s,h,rfl,k⟩

end Oct.Margin
