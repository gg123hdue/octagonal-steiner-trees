import OctLatticeSectorAxis

/-!
One frame for both signs and both pure parameters. Every model comparison fixes the vertical axis as a line.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

namespace Sector

open Motion (Colour ray)
open Bridge.Rooted

def shape (t : ℝ) (i : Colour) : V :=
  if t = 0 then if i = 0 then east else if i = 1 then north else west
  else if i = 0 then north else if i = 1 then west else east

theorem allowed (t : ℝ) (i : Colour) : Allowed (shape t i) := by
  unfold shape
  split_ifs <;> simp [Allowed,west,east,north]

theorem pure_frame {t : ℝ} (p : t = 0 ∨ t = 1) :
    ∃ F, Move F ∧ ∀ i, F (ray t i) = shape t i := by
  rcases p with rfl|rfl
  · refine ⟨cw,cw_move,?_⟩
    intro i
    fin_cases i <;> ext <;> norm_num [shape,west,east,north,ray,cw,u]
    nlinarith only [r_sq]
  refine ⟨_,neg_move.comp (spin_move 2),?_⟩
  intro i
  fin_cases i <;> ext <;> norm_num [shape,west,east,north,ray,spin_two]

theorem frame {t s : ℝ} (p : t = 0 ∨ t = 1) (k : s*s = 1) :
    ∃ F, Move F ∧ ∀ i, F (s • ray t i) = shape t i := by
  have sign : s = 1 ∨ s = -1 := by
    rcases mul_eq_zero.mp (show (s-1)*(s+1)=0 by nlinarith only [k]) with e|e
    · exact .inl (sub_eq_zero.mp e)
    exact .inr (eq_neg_of_add_eq_zero_left e)
  obtain ⟨F,m,z⟩ := pure_frame p
  rcases sign with rfl|rfl
  · exact ⟨F,m,by simpa⟩
  exact ⟨_,m.comp neg_move,fun i => by simpa using z i⟩

variable {M J : Type} [Fintype M] [Fintype J] {A : Topology M J}
    {t s : ℝ} {l : M ⊕ J → ℝ} {F : V → V}

theorem axis_ray (g : Rigid A (A.nodePoint t l)) (e : M ⊕ J)
    (a : Skeleton.Centre A (some e)) (b : Skeleton.Centre A (A.parent e)) :
    shape t (A.colour e) = north := by
  have p := Skeleton.choice (rigid_pure g).1 g e a b
  have h := Skeleton.central_ray g e a b 0
  rw [p] at h ⊢
  generalize A.colour e = i at h ⊢
  fin_cases i
  · simp [shape]
  · simp [shape]
  exact (h (by norm_num [dot,ray])).elim

/-- The comparison is made in differences so that the absolute origins
of the two normalized drawings never have to coincide. -/
structure Alignment (A : Topology M J) (t : ℝ) (l : M ⊕ J → ℝ) (F : V → V) where
  w : Node M J → V
  names : Skeleton.Match A w
  back : V → V
  move : Move back
  points : ∀ i j, back (w i - w j) = F (A.nodePoint t l i - A.nodePoint t l j)

theorem align_exists (g : Rigid A (A.nodePoint t l)) (m : Move F) :
    Nonempty (Alignment A t l F) := by
  obtain ⟨a,H,h,k⟩ := g
  obtain ⟨d⟩ := Skeleton.labeling k
  obtain ⟨J,v,left,_⟩ := h.inverse
  refine ⟨_,d,_,m.comp v,?_⟩
  intro i j
  change F (J (a + H _ - (a + H _))) = _
  rw [add_sub_add_left_eq_sub,← h.sub,left _]

theorem Alignment.vertical (z : Alignment A t l F) (g : Rigid A (A.nodePoint t l))
    (m : Move F) (nz : s ≠ 0) (orient : ∀ i, F (s • ray t i) = shape t i) :
    (z.back north).1 = 0 := by
  obtain ⟨e,a,b⟩ := z.names.central
  have r := (orient (A.colour e)).trans (axis_ray g e a b)
  rw [m.scalar] at r
  have x : (F (ray t (A.colour e))).1 = 0 :=
    (mul_eq_zero.mp (show s * (F (ray t (A.colour e))).1 = 0 from congrArg Prod.fst r)).resolve_left nz

  have edge := (z.names.edge _ _).mpr (Skeleton.edge A e)
  have v := Skeleton.vertical ((z.names.centre _).mpr a) ((z.names.centre _).mpr b) edge
  change (Skeleton.At _).1 = (Skeleton.At _).1 at v
  rw [z.names.point,z.names.point] at v
  let d := z.w (some e) - z.w (A.parent e)
  have equal : d = d.2 • north := by ext <;> simp [d,north,v]
  have k : d.2 ≠ 0 := by
    intro bad
    exact z.names.nonzero e (equal.trans (by rw [bad,zero_smul]))
  have img := z.points (some e) (A.parent e)
  rw [A.difference] at img
  change z.back d = F ((A.sgn e * l e) • ray t (A.colour e)) at img
  rw [equal,z.move.scalar,m.scalar] at img
  have q := congrArg Prod.fst img
  simp only [Prod.smul_fst,smul_eq_mul,x,mul_zero] at q
  exact (mul_eq_zero.mp q).resolve_left k

end Sector

end Assembly

end
end Oct.Lattice
