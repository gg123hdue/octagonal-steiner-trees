import OctEfficientRecovery
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Oct.Narrow.Efficient
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Proximity Oct.NearBlocks Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w h : V} {m : ℝ}


variable {n : ℕ}

open Oct.Model Metric

open Oct.Narrow.Width

theorem whole_small (p : Layout s A P) (q : Layout t B Q)
    (nn : 0 ≤ D) (qp : Near Q P D) (lp : P.length ≤ n)
    (tiny : ∀ b ∈ P, b.scale ≤ 4*r/3*D) :
    hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ (1+8*(n:ℝ))*D := by
  have small : ∀ b ∈ P, b.scale ≤ 2*D := fun b h =>
    (tiny b h).trans (mul_le_mul_of_nonneg_right (by linarith [r_hi]) nn)
  have cost (x : Plane) (hx : x ∈ s) (y : Plane) (hy : y ∈ t) :
      dist x y ≤ (1+8*(n:ℝ))*D := by
    obtain ⟨z,hz,c⟩ := qp y ((compact q).2.2.1 hy)
    have e := small_diam p small ((compact p).2.2.1 hx) hz
    have up : (P.length:ℝ) ≤ n := by exact_mod_cast lp
    linarith only [e,c,dist_triangle_right x y z,mul_le_mul_of_nonneg_right up nn]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by have := Images.two p;omega : 0<s.card)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by have := Images.two q;omega : 0<t.card)
  exact Metric.hausdorffDist_le_of_mem_dist (by positivity : 0 ≤ (1+8*(n:ℝ))*D)
    (fun _ hu => ⟨_,hy,cost _ hu _ hy⟩) (fun z hz => ⟨_,hx,by rw [dist_comm];exact cost _ hx z hz⟩)

theorem save_one (lp : P.length ≤ n) (large : ∃ b ∈ P, 4*r/3*D < b.scale) :
    Count P D ≤ n-1 := by
  obtain ⟨a,ma,hi⟩ := large
  have sub : P.toFinset.filter (fun b => b.scale ≤ 4*r/3*D) ⊂ P.toFinset := by
    refine ⟨filter_subset _ _,fun le => hi.not_ge ?_⟩
    exact (mem_filter.mp (le (List.mem_toFinset.mpr ma))).2
  have sm := card_lt_card sub
  have le := P.toFinset_card_le
  unfold Count
  omega

theorem efficient (p : Layout s A P) (q : Layout t B Q)
    (lp : P.length ≤ n) (lq : Q.length ≤ n) :
    hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
      min (424*(n:ℝ)) (1365/2+165/2*(n:ℝ))*hausdorffDist (ink P) (ink Q) := by
  have hn := p.size.1
  have n1 : 1 ≤ n := by omega
  have kn : (1:ℝ) ≤ n := by exact_mod_cast n1
  have price : 0 ≤ min (424*(n:ℝ)) (1365/2+165/2*(n:ℝ)) := by
    exact le_min (by positivity) (by positivity)
  have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (compact p).2.1.nonempty (compact q).2.1.nonempty
    (compact p).1.isBounded (compact q).1.isBounded
  let D := Metric.hausdorffDist (ink P) (ink Q)
  have dn : 0 ≤ D := Metric.hausdorffDist_nonneg
  rcases dn.eq_or_lt with z|pos
  · have same := ((compact p).1.isClosed.hausdorffDist_zero_iff_eq (compact q).1.isClosed finite).mp z.symm
    rw [Recover.terminals_eq p q same,Metric.hausdorffDist_self_zero];exact mul_nonneg price dn
  have reach {C E : Set Plane} (ce : Metric.hausdorffEDist C E ≠ ⊤) (co : IsCompact E) (hn : E.Nonempty)
      (eq : D = Metric.hausdorffDist C E) (z : Plane) (h : z ∈ C) : ∃ y ∈ E, dist z y ≤ D := by
    obtain ⟨y,my,e⟩ := co.exists_isMinOn hn ((continuous_const (y:=z)).dist continuous_id).continuousOn
    refine ⟨_,my,?_⟩
    by_contra! hi
    obtain ⟨w,hw,low⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt h (eq ▸ hi) ce
    exact low.not_ge (e hw)
  have pq : Near P Q D := reach finite (compact q).1 (compact q).2.1.nonempty rfl
  have qp : Near Q P D := reach (by rw [Metric.hausdorffEDist_comm];exact finite)
    (compact p).1 (compact p).2.1.nonempty Metric.hausdorffDist_comm
  have cheap : 1+8*(n:ℝ) ≤ min (424*(n:ℝ)) (1365/2+165/2*(n:ℝ)) :=
    le_min (by linarith) (by linarith)
  by_cases left : ∃ b ∈ P, 4*r/3*D < b.scale
  · by_cases right : ∃ b ∈ Q, 4*r/3*D < b.scale
    · by_cases one : n=1
      · subst n
        by_cases ok : Room P D
        · by_cases good : Room Q D
          · have up := LocalBound.sharp_hausdorff p q lp lq ok good
            norm_num [LocalBound.cap] at up ⊢
            linarith
          have y := single_small q p pos pq lq good
          rw [Metric.hausdorffDist_comm] at y
          norm_num;linarith
        have y := single_small p q pos qp lp ok
        norm_num;linarith
      have le : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      apply (from_count p q (save_one lp left) (save_one lq right)).trans
      apply mul_le_mul_of_nonneg_right _ dn
      rw [Nat.cast_sub n1,Nat.cast_one]
      exact le_min (by linarith) (by linarith)
    push Not at right
    have y := whole_small q p dn pq lq right
    rw [Metric.hausdorffDist_comm] at y
    exact y.trans (mul_le_mul_of_nonneg_right cheap dn)
  push Not at left
  exact (whole_small p q dn qp lp left).trans (mul_le_mul_of_nonneg_right cheap dn)

end Oct.Narrow.Efficient
#print axioms Oct.Narrow.Efficient.efficient
