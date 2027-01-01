import OctDilation
import MarkedSteiner
/-! Formal reduction of the marked octagonal problem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset
open scoped Classical

section
variable {X : Type*} [DecidableEq X] {d : X → X → ℝ} {s : Finset X} {r : ℝ}

theorem tree_diameter (g : Travel d) (t : TreeCost d s r) :
    ∀ i ∈ s, ∀ j ∈ s, d i j ≤ r := by
  induction t with
  | nil => simp
  | point x => simp [g.refl]
  | @edge s x y w t _ hy ih =>
    intro i hi j hj
    rcases mem_insert.mp hi with rfl|hi₁ <;> rcases mem_insert.mp hj with rfl|hj₁
    · rw [g.refl]
      exact add_nonneg (g.nn _ _) (by simpa [g.refl] using ih y hy y hy)
    · exact (g.tri _ y _).trans (add_le_add le_rfl (ih y hy j hj₁))
    · rw [g.sym]
      exact (g.tri _ y _).trans (add_le_add le_rfl (ih y hy i hi₁))
    · exact (ih i hi₁ j hj₁).trans (le_add_of_nonneg_left (g.nn _ _))

end
variable {V : Type*} [DecidableEq V] {D : Complex V} {s : Finset (Label D)}
  {x : V → Vec} {i j : Label D}

theorem diameter (h : Polygon D) (x : V → Vec) (hi : i ∈ s) (hj : j ∈ s) :
    labelDist D (dev x) i j ≤ cost D s x := by
  obtain ⟨U,a,t,_⟩ := steiner_tree (h.travel (dev x)) (h.continuous _) (s.image (asPoint D))
  exact tree_diameter (h.travel _) t _ (a (mem_image_of_mem _ hi)) _
    (a (mem_image_of_mem _ hj))

theorem coord (x y : Vec) : dist x y ≤ dist (Plane.mk x) (Plane.mk y) := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Plane.dist_def,Lattice.N]
  exact le_add_of_nonneg_right (mul_nonneg Lattice.q_nn
    (le_min (abs_nonneg _) (abs_nonneg _)))

theorem radius (h : Polygon D) (x : V → Vec) (hi : i ∈ s) (hj : j ∈ s) :
    dist (x i.val) (x j.val) ≤ cost D s x :=
  (coord _ _).trans ((h.label_chord (dev x) i j).trans (diameter h x hi hj))

def plain (D : Complex V) (s : Finset (Label D)) (x : V → Vec) :=
  price (labelDist D (dev x)) s

theorem plain_ultra (h : Polygon D) (x : V → Vec) :
    Ultra (bottle (labelDist D (dev x))) :=
  bottle_ultra (joined h x).symm

theorem plain_nn (h : Polygon D) (s : Finset (Label D)) (x : V → Vec) :
    0 ≤ plain D s x := mass_nonneg (plain_ultra h x) s

theorem small (h : Polygon D) (x : V → Vec) (hs : s.card ≤ 2) :
    plain D s x ≤ cost D s x := by
  have z := nonneg h s x
  unfold plain price
  rcases (show s.card=0 ∨ s.card=1 ∨ s.card=2 by omega) with a|a|a
  · rw [card_eq_zero.mp a,mass_empty]; exact nonneg h _ _
  · obtain ⟨i,rfl⟩ := card_eq_one.mp a
    rw [mass_single]; exact z
  · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp a
    rw [mass_pair (plain_ultra h x)]
    exact (bottle_edge (show 0 ≤ labelDist D (dev x) i j from
      (h.travel _).nn _ _)).trans (diameter h x (by simp) (by simp))

theorem many (h : Polygon D) (x : V → Vec) (bad : cost D s x < alpha * plain D s x) :
    3 ≤ s.card := by
  by_contra! b
  have le := small h x (Nat.le_of_lt_succ b)
  exact (not_le.mpr bad)
    ((mul_le_of_le_one_left (plain_nn h _ _) alpha_lt_one.le).trans le)

theorem positive_plain (h : Polygon D) (x : V → Vec) (hs : 0 < plain D s x) :
    0 < cost D s x := by
  by_contra! small
  obtain ⟨i,hi,j,hj,k⟩ : ∃ i ∈ s, ∃ j ∈ s, 0 < bottle (labelDist D (dev x)) i j := by
    by_contra! hyp
    have h0 : mass (bottle (labelDist D (dev x))) s ≤ 0 := by
      rcases s.eq_empty_or_nonempty with e|ne
      · simp [e]
      rw [mass_of_level (plain_ultra h x) ne (δ:=0)
        (fun i hi j hj _ => le_antisymm (hyp i hi j hj) (bottle_nonneg _ _ _))]
      simp
    exact (not_le.mpr hs) h0
  exact (not_le.mpr k) ((bottle_edge (show 0 ≤ labelDist D (dev x) i j from
      (h.travel _).nn _ _)).trans ((diameter h x hi hj).trans small))

end Oct.Extremal
