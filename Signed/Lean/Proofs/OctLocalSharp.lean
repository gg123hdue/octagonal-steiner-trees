import OctLocalDegree
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace Oct.LocalBound
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Model Oct.Firm
open scoped Classical
local notation "V" => ℝ × ℝ
variable {x y t D M : ℝ}

open Sector
variable {s t' : Finset Plane} {P Q : List Block}
  {a b c d a' b' : Block} {A B : Assembly.Matrix} {i j z : Plane}

open Oct.Proximity

variable {k : ℕ}

theorem far_degree (p : Layout s A P) (q : Layout t' B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (za : z ∈ a.sites)
    (over : ∀ v ∈ t', cap k*D < dist z v) :
    ∃ U : Finset Plane, U ⊆ a.sites ∧ z ∈ U ∧ k<U.card ∧ ∀ v ∈ U, ¬ Leaf P v := by
  obtain ⟨i,mi,rfl⟩ := mem_image.mp za
  rw [← check_terminals] at mi
  simp only [Model.six,mem_insert,mem_singleton] at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact degree_on p q hd pq qp lp lq ma (.inl rfl) (.inl rfl) over
  · exact degree_on p q hd pq qp lp lq ma (.inl rfl) (.inr (.inl rfl)) over
  · exact degree_on p q hd pq qp lp lq ma (.inl rfl) (.inr (.inr rfl)) over
  · rw [← a.opp_p2] at over ⊢
    exact degree_on p q hd pq qp lp lq ma (.inr rfl) (.inr (.inr rfl)) over
  · rw [← a.opp_p1] at over ⊢
    exact degree_on p q hd pq qp lp lq ma (.inr rfl) (.inr (.inl rfl)) over
  rw [← a.opp_p0] at over ⊢
  exact degree_on p q hd pq qp lp lq ma (.inr rfl) (.inl rfl) over

theorem sharp_directed (p : Layout s A P) (q : Layout t' B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (n : P.length ≤ k) (z : Plane) (hz : z ∈ s) :
    ∃ v ∈ t', dist z v ≤ cap (k/2)*D := by
  by_contra! far
  obtain ⟨a,ma,za⟩ := (p.tree.cover z).mp hz
  obtain ⟨U,ua,zu,hu,nu⟩ := far_degree p q hd pq qp lp lq ma za far
  obtain ⟨b,mb,ne,zb⟩ := another ma za (nu _ zu)
  obtain ⟨W,wb,zw,hw,nw⟩ := far_degree p q hd pq qp lp lq mb zb far
  have many := count_pair p.incidence ma mb ne ua wb zu zw nu nw
  omega

theorem sharp_local (p : Layout s A P) (q : Layout t' B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (n : P.length ≤ k) (n' : Q.length ≤ k) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane) ≤ cap (k/2)*D :=
  Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (le_trans zero_le_one (one_cap _)) hd.le)
    (sharp_directed p q hd pq qp lp lq n) (sharp_directed q p hd qp pq lq lp n')

/-- Sharp local modulus for common Hausdorff radius at most one
eightieth of the smallest block scale on the two sides. -/
theorem sharp_hausdorff (p : Layout s A P) (q : Layout t' B Q)
    (n : P.length ≤ k) (n' : Q.length ≤ k)
    (lp : Room P (Metric.hausdorffDist (ink P) (ink Q)))
    (lq : Room Q (Metric.hausdorffDist (ink P) (ink Q))) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane) ≤ cap (k/2)*Metric.hausdorffDist (ink P) (ink Q) := by
  have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (compact p).2.1.nonempty (compact q).2.1.nonempty
    (compact p).1.isBounded (compact q).1.isBounded
  let D := Metric.hausdorffDist (ink P) (ink Q)
  have dn : 0 ≤ D := Metric.hausdorffDist_nonneg
  rcases dn.eq_or_lt with z|pos
  · have same := ((compact p).1.isClosed.hausdorffDist_zero_iff_eq (compact q).1.isClosed finite).mp z.symm
    rw [Recover.terminals_eq p q same,Metric.hausdorffDist_self_zero];exact mul_nonneg (le_trans zero_le_one (one_cap _)) dn
  have reach {C E : Set Plane} (ce : Metric.hausdorffEDist C E ≠ ⊤) (co : IsCompact E) (hn : E.Nonempty)
      (eq : D = Metric.hausdorffDist C E) (z : Plane) (h : z ∈ C) : ∃ y ∈ E, dist z y ≤ D := by
    obtain ⟨y,my,e⟩ := co.exists_isMinOn hn ((continuous_const (y:=z)).dist continuous_id).continuousOn
    refine ⟨_,my,?_⟩
    by_contra! hi
    obtain ⟨w,hw,low⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt h (eq ▸ hi) ce
    exact low.not_ge (e hw)
  exact sharp_local p q pos
    (reach finite (compact q).1 (compact q).2.1.nonempty rfl)
    (reach (by rw [Metric.hausdorffEDist_comm];exact finite) (compact p).1 (compact p).2.1.nonempty
      Metric.hausdorffDist_comm) lp lq n n'

end Oct.LocalBound
#print axioms Oct.LocalBound.sharp_hausdorff
