import MotionConclusion

/-! A strict violation transfers without any increase in the number of marks.
Auxiliary labels in the lifted disk are unrestricted. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Extremal Finset Filter
open scoped Topology Classical
namespace Oct.Motion.PlaneLift

variable {s : Finset Plane} {K : List (Plane × Plane)}

theorem fails_of_network (net : Network s K) (bad : weight dist K < Oct.alpha * terminalPrice s) :
    Fails s.card := by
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
  exact (upper.trans_lt small).trans_le (mul_le_mul_of_nonneg_left lift Oct.alpha_pos.le)

theorem fails_of_plane (bad : steiner dist s < Oct.alpha * terminalPrice s) :
    Fails s.card := by
  by_contra safe
  apply bad.not_ge
  obtain ⟨L,h⟩ := exists_network s
  apply le_csInf (show (netCosts dist s).Nonempty from ⟨_,L,h,rfl⟩)
  rintro w ⟨K,k,rfl⟩
  exact le_of_not_gt fun e => safe (fails_of_network k e)

theorem smaller_disk (bad : steiner dist s < Oct.alpha * terminalPrice s) :
    ∃ m, Least m ∧ m ≤ s.card := by
  obtain ⟨V,_,D,B,x,g,v,eq,h⟩ := fails_of_plane bad
  rw [← eq]
  exact least_of_bad g v h

theorem bounded_plane (s : Finset Plane)
    (h : ∀ m ≤ s.card, ¬Least m) :
    Oct.alpha * terminalPrice s ≤ steiner dist s := by
  by_contra! bad
  obtain ⟨m,w,b⟩ := smaller_disk bad
  exact h m b w

end Oct.Motion.PlaneLift
