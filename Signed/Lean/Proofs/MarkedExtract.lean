import MarkedReduce

/-!
Closing the reduction to a positive disk. All inputs needed here are the
oriented polygon, the numerical strict violation, and two conditions on
the comparison metric. No irreducibility, cut, or positivity hypothesis
is imposed. The comparison parameter is the multiplier of the price.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical

theorem tree_pair {X : Type*} [DecidableEq X] {d : X → X → ℝ} (g : Travel d)
    {A : Finset X} {c : ℝ} (h : MST.TreeCost d A c) :
    ∀ x ∈ A, ∀ y ∈ A, d x y ≤ c := by
  induction h with
  | nil => simp
  | point a => simp [g.refl]
  | @edge s u v w old _ hv ih =>
    intro x hx y hy
    rcases mem_insert.mp hx with rfl|lx <;> rcases mem_insert.mp hy with rfl|ly
    · rw [g.refl]
      have z := ih v hv v hv
      rw [g.refl] at z
      exact add_nonneg (g.nn _ _) z
    · exact (g.tri _ v _).trans (add_le_add le_rfl (ih _ hv _ ly))
    · rw [g.sym x]
      exact (g.tri _ v _).trans (add_le_add le_rfl (ih _ hv _ lx))
    · exact (ih _ lx _ ly).trans (le_add_of_nonneg_left (g.nn _ _))

theorem Linked.length_bound {X : Type*} {d : X → X → ℝ} (g : Travel d)
    {K : List (X × X)} {x y : X} (h : Linked K x y) : d x y ≤ weight d K := by
  have r : Reaches {x} {x,y} K := by
    intro P hp hk z hz
    have a := hp x (mem_singleton_self _)
    rcases mem_insert.mp hz with rfl|e
    · exact a
    · rw [mem_singleton.mp e]; exact (h P hk).mp a
  obtain ⟨U,c,sub,t,le,_⟩ := r.advance g (.point x)
  rw [add_zero] at le
  exact (tree_pair g t x (sub (by simp)) y (sub (by simp))).trans le

variable {V : Type*} [DecidableEq V] {E : Type} [PseudoMetricSpace E]
  {D B : Complex V} {p : V → Plane} {f : Plane → E} {α : ℝ} {m : ℕ}

theorem Solid.mark_dist (g : Solid D p) (A : Finset (Label D))
    {x y : Label D} (hx : x ∈ A) (hy : y ∈ A) : labelDist D p x y ≤ markedS D p A := by
  obtain ⟨K,n,c⟩ := g.minimum A
  have linked := n _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  exact (linked.length_bound g.travel).trans_eq c

theorem Solid.two_safe (g : Solid D p) (nn : 0 ≤ α)
    (scalar : ∀ x y, α * dist (f x) (f y) ≤ dist x y)
    (A : Finset (Label D)) (small : A.card ≤ 2) :
    α * MST.price (wire D p f) A ≤ markedS D p A := by
  have ns : 0 ≤ markedS D p A := by
    obtain ⟨K,_,c⟩ := g.minimum A
    exact (g.travel.nonneg K).trans_eq c
  rcases small.eq_or_lt with two|lt
  · obtain ⟨x,y,_,eq⟩ := card_eq_two.mp two
    subst A
    rw [MST.price,MST.mass_pair (MST.bottle_ultra (g.wire_sym f))]
    have ne : 0 ≤ wire D p f x y := ((g (asPoint _ x) (asPoint _ y)).changeDev (f ∘ develop D p)).nonneg
    apply (mul_le_mul_of_nonneg_left (MST.bottle_edge ne) nn).trans
    apply le_trans _ (g.mark_dist {x,y} (x:=x) (y:=y) (by simp) (by simp))
    have bound (X Y : Point D) (l : List (Face D)) (c : ℝ)
        (r : Route (panel D) (develop D p) X Y l c) :
        α * intrinsic (panel D) (f ∘ develop D p) X Y ≤ c := by
      induction r with
      | nil => simp
      | @step X Z Y l c i hx hz old ih =>
        let dev := f ∘ develop D p
        have one := Route.one (face:=panel D) (dev:=dev) (x:=X) (y:=Z) i hx hz
        have chain := one.joined.triangle (old.joined.changeDev dev)
        have q := mul_le_mul_of_nonneg_left chain nn
        rw [mul_add] at q
        exact q.trans (add_le_add ((mul_le_mul_of_nonneg_left one.bound nn).trans (scalar _ _)) ih)
    exact (g (asPoint _ x) (asPoint _ y)).lower (fun r => bound _ _ _ _ r)
  · by_cases z : A.card = 0
    · rw [card_eq_zero.mp z,MST.price,MST.mass_empty,mul_zero]
      simpa [card_eq_zero.mp z] using ns
    · obtain ⟨x,e⟩ := card_eq_one.mp (show A.card=1 by omega)
      subst A
      rw [MST.price,MST.mass_single,mul_zero]
      exact ns

theorem Piece.polygon (g : Piece B p) (bad : Violation B p f α m)
    (nn : 0 ≤ α) (scalar : ∀ x y, α * dist (f x) (f y) ≤ dist x y) :
    Polygon B ∧ Valid B p := by
  rcases g with yes|⟨a,h,rfl⟩
  · exact yes
  · obtain ⟨A,_,lt⟩ := bad
    have small : A.card ≤ 2 := by
      have k := card_le_univ A
      simpa only [Label,Fintype.card_coe,vertices,singleton_biUnion,id_eq,h] using k
    exact (not_le.mpr lt ((singleton_solid a p).two_safe nn scalar A small)).elim

/-- A violation in an arbitrary oriented disk yields a positive violation
with at most as many labels and at most the original mark budget. -/
theorem extract_positive (D : Complex V) (g : Polygon D) (valid : Valid D p)
    (bad : Violation D p f α m) (rail : Rail f) (nn : 0 ≤ α)
    (scalar : ∀ x y, α * dist (f x) (f y) ≤ dist x y) :
    ∃ B : Complex V, Polygon B ∧ Positive B p ∧ Violation B p f α m ∧
       (vertices B).card ≤ (vertices D).card := by
  by_cases small : Smaller D p f α m
  · obtain ⟨C,part,lt,viol⟩ := small
    obtain ⟨gc,vc⟩ := part.polygon viol nn scalar
    obtain ⟨B,b,h,u,c⟩ := extract_positive C gc vc viol rail nn scalar
    exact ⟨B,b,h,u,c.trans lt.le⟩
  · obtain ⟨B,h,pos,v⟩ := minimal_positive rail nn g valid bad small
    exact ⟨B,h.disk,pos,v,by rw [h.boundary.same]⟩
termination_by (vertices D).card

theorem rounded_scalar (n : ℕ) (nn : 0 ≤ α) (low : α * Smooth.kappa n ≤ 1) (x y : Plane) :
    α * dist (Rounded.ofPlane n x) (Rounded.ofPlane n y) ≤ dist x y := by
  rw [Rounded.dist_def,Plane.dist_def]
  apply (mul_le_mul_of_nonneg_left (Smooth.G_le _ _) nn).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (Lattice.N_nonneg _) low

theorem rounded_positive (n : ℕ) (nn : 0 ≤ α) (low : α * Smooth.kappa n ≤ 1)
    (g : Polygon D) (valid : Valid D p) (bad : Violation D p (Rounded.ofPlane n) α m) :
    ∃ B : Complex V, Polygon B ∧ Positive B p ∧ Violation B p (Rounded.ofPlane n) α m ∧
       (vertices B).card ≤ (vertices D).card :=
  extract_positive D g valid bad (rail_rounded n) nn (rounded_scalar n nn low)

end Oct.Marked
