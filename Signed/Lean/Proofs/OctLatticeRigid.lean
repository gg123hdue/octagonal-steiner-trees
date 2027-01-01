import OctLatticeMatching

/-!
The central rod fixes the pure parameter and the abstract tree fixes all nine lengths.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

open Bridge.Rooted
namespace Skeleton

variable {M J : Type} [Fintype M] [Fintype J]
    {A : Topology M J} {w : Node M J → ℝ × ℝ}
    {t : ℝ} {l : M ⊕ J → ℝ} {F : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ}

theorem edge (A : Topology M J) (e : M ⊕ J) : Next A (some e) (A.parent e) :=
  .inr (List.mem_map.mpr ⟨e,mem_toList.mpr (mem_univ _),rfl⟩)

theorem inside (h : t = 0 ∨ t = 1) : 0 ≤ t ∧ t ≤ 1 := by rcases h with rfl|rfl <;> simp

omit [Fintype M] [Fintype J] in
theorem norm_diff (p : t = 0 ∨ t = 1) (pos : ∀ e, 0 < l e) (A : Topology M J)
    (e : M ⊕ J) : N (A.diff t l e) = l e := by
  have h : |A.sgn e| = 1 := by
    rcases (mul_eq_zero.mp (show (A.sgn e-1)*(A.sgn e+1)=0 by
      nlinarith only [A.unit e])) with a|a
    · rw [sub_eq_zero.mp a,abs_one]
    rw [eq_neg_of_add_eq_zero_left a,abs_neg,abs_one]
  change N ((A.sgn e * l e) • Motion.ray t (A.colour e)) = _
  rw [N_smul,abs_mul,h,abs_of_pos (pos e),Motion.ray_unit (inside p).1 (inside p).2,one_mul,mul_one]

def cost (A : Topology M J) (x y : Node M J) : ℝ :=
  if Centre A x ↔ Centre A y then 1/2 else if Border x ∨ Border y then 1/4 else (1+r)/4

theorem Match.cost_eq (g : Match A w) (x y : Node M J) (h : Next A x y) :
    N (w x - w y) = cost A x y := by
  have d := distance ((g.edge x y).mpr h)
  rw [Plane.dist_def,show (site (g.index x)).pt = w x from g.point _,
    show (site (g.index y)).pt = w y from g.point _] at d
  simpa only [bill,g.centre,g.tip,cost] using d

theorem cost_eq (p : t = 0 ∨ t = 1) (h : Rigid A (A.nodePoint t l))
    (pos : ∀ e, 0 < l e) (e : M ⊕ J) :
    l e = cost A (some e) (A.parent e) := by
  obtain ⟨a,F,hF,d⟩ := h
  obtain ⟨g⟩ := labeling d
  have eq := g.cost_eq _ _ (Skeleton.edge A e)
  rwa [add_sub_add_left_eq_sub,← hF.sub,hF.norm,A.difference,norm_diff p pos] at eq

theorem Match.central (g : Match A w) :
    ∃ e : M ⊕ J, Centre A (some e) ∧ Centre A (A.parent e) := by
  obtain ⟨x,hx⟩ := g.index.surjective 7
  obtain ⟨y,hy⟩ := g.index.surjective 8
  have a := (g.centre x).mp (Or.inl hx)
  have b := (g.centre y).mp (Or.inr hy)
  have k := (g.edge x y).mp (by rw [hx,hy];exact middle_link)
  rcases k with k|k
  · obtain ⟨e,_,u⟩ := List.mem_map.mp k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
    exact ⟨e,b,a⟩
  obtain ⟨e,_,u⟩ := List.mem_map.mp k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
  exact ⟨e,a,b⟩

theorem Match.skew (g : Match A w) (e f : M ⊕ J) (a : Centre A (some e))
    (b : Centre A (A.parent e)) :
    dot (w (some e) - w (A.parent e)) (w (some f) - w (A.parent f)) ≠ 0 := by
  have ydiff (i : M ⊕ J) : (w (some i)).2 ≠ (w (A.parent i)).2 := by
    rw [← g.point,← g.point]
    intro he
    have d := unique he
    have m := (g.edge _ _).mpr (Skeleton.edge A i)
    rw [d] at m
    exact irreflexive _ m
  have vert := vertical ((g.centre _).mpr a) ((g.centre _).mpr b)
    ((g.edge _ _).mpr (Skeleton.edge A e))
  change (At _).1 = (At _).1 at vert
  rw [g.point,g.point] at vert
  simp only [dot,Prod.fst_sub,Prod.snd_sub,vert,sub_self,zero_mul,zero_add]
  exact mul_ne_zero (sub_ne_zero.mpr (ydiff e)) (sub_ne_zero.mpr (ydiff f))

theorem moved (m : Move F) (x y : ℝ × ℝ) : dot (F x) (F y) = dot x y := by
  have expand (a b : ℝ × ℝ) : sqLen (a+b) = sqLen a + sqLen b + 2*dot a b := by
    simp [dot,sqLen]
    ring
  have h := m.euclidean (x+y)
  rw [m.add_eq,expand,expand,m.euclidean,m.euclidean] at h
  linarith only [h]

theorem Match.colours (g : Match A w) (c : Motion.Colour) : ∃ e, A.colour e = c := by
  have size : Fintype.card (Node M J) = 10 := Fintype.card_congr g.index
  rw [Fintype.card_option] at size
  have rank := A.edge_count
  rw [Fintype.card_sum] at size rank
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  have all : ∀ a b c d : Motion.Colour, a ≠ b → a ≠ c → b ≠ c →
      a = d ∨ b = d ∨ c = d := by decide +kernel
  rcases all _ _ _ c (A.before j true) (A.before j false) (A.after j) with h|h|h
  · exact ⟨_,h⟩
  · exact ⟨_,h⟩
  exact ⟨_,h⟩

theorem central_ray (h : Rigid A (A.nodePoint t l))
    (e : M ⊕ J) (a : Centre A (some e)) (b : Centre A (A.parent e))
    (c : Motion.Colour) : dot (Motion.ray t (A.colour e)) (Motion.ray t c) ≠ 0 := by
  obtain ⟨v,F,hF,d⟩ := h
  obtain ⟨g⟩ := labeling d
  obtain ⟨f,rfl⟩ := g.colours c
  have k := g.skew e f a b
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← hF.sub,← hF.sub,
    moved hF,A.difference,A.difference] at k
  intro z
  apply k
  have sc (a b : ℝ) (x y : ℝ × ℝ) : dot (a • x) (b • y) = a*b*dot x y := by
    simp [dot]
    ring

  change dot ((A.sgn e * l e) • Motion.ray t (A.colour e))
    ((A.sgn f * l f) • Motion.ray t (A.colour f)) = 0
  rw [sc,z,mul_zero]

theorem choice (p : t = 0 ∨ t = 1) (h : Rigid A (A.nodePoint t l))
    (e : M ⊕ J) (a : Centre A (some e)) (b : Centre A (A.parent e)) :
    t = if A.colour e = 0 then 1 else 0 := by
  have d := central_ray h e a b
  generalize A.colour e = i at d ⊢
  rcases p with rfl|rfl
  · have n : i ≠ 0 := by
      rintro rfl
      exact d 2 (by norm_num [dot,Motion.ray])
    rw [ite_eq_right n]
  have z : i = 0 := by
    fin_cases i
    · rfl
    · exact (d 2 (by norm_num [dot,Motion.ray];ring)).elim
    exact (d 1 (by norm_num [dot,Motion.ray];ring)).elim
  rw [ite_eq_left z]

end Skeleton

/-- A fixed oriented and coloured tree admits at most one normalized model,
independent of how the labels are permuted by the two congruences. -/
theorem rigid_unique {M J : Type} [Fintype M] [Fintype J] {A : Motion.Tree M J}
    {t u : ℝ} {l k : M ⊕ J → ℝ}
    (pt : t = 0 ∨ t = 1) (pu : u = 0 ∨ u = 1)
    (a : Rigid A (A.nodePoint t l)) (b : Rigid A (A.nodePoint u k))
    (hl : ∀ e, 0 < l e) (hk : ∀ e, 0 < k e) : t = u ∧ l = k := by

  obtain ⟨_,_,_,h⟩ := show Rigid A (A.nodePoint t l) from a
  obtain ⟨g⟩ := Skeleton.labeling h
  obtain ⟨e,c,d⟩ := g.central
  exact ⟨(Skeleton.choice pt a e c d).trans (Skeleton.choice pu b e c d).symm,
    funext fun f => (Skeleton.cost_eq pt a hl f).trans (Skeleton.cost_eq pu b hk f).symm⟩

end Assembly

end
end Oct.Lattice
