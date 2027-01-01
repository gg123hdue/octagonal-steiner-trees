import OctNearGlobal
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Oct.NearBlocks
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
variable {s t l r' : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {D R : ℝ}

open Oct.Proximity
local notation "V" => ℝ × ℝ
variable {S k l m i : ℝ} {d f g : V} {w z' : Plane}


/-- Parameter S need only bound access to the large part of each drawing.
The matching hypothesis itself is local to a single junction. -/
def Both (P Q : List Block) :=
  ∀ {D S}, 0 < D → D ≤ S → Near P Q D → Near Q P D →
    MatchingRule P Q D S

theorem linear {n : ℕ} (hn : 1 ≤ n) (p : Layout s A P) (q : Layout t B Q)
    (lp : P.length ≤ n) (lq : Q.length ≤ n)
    (mp : Both P Q) (mq : Both Q P) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
      2^40*(n : ℝ)*Metric.hausdorffDist (ink P) (ink Q) := by
  have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (compact p).2.1.nonempty (compact q).2.1.nonempty
    (compact p).1.isBounded (compact q).1.isBounded
  let D := Metric.hausdorffDist (ink P) (ink Q)
  have dn : 0 ≤ D := Metric.hausdorffDist_nonneg
  rcases dn.eq_or_lt with z|pos
  · have same := ((compact p).1.isClosed.hausdorffDist_zero_iff_eq (compact q).1.isClosed finite).mp z.symm
    rw [Recover.terminals_eq p q same,Metric.hausdorffDist_self_zero];exact mul_nonneg (by positivity) dn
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
  have nd : D ≤ n*D := le_mul_of_one_le_left dn (by exact_mod_cast hn)
  let S : ℝ := 257*n*D
  have ds : D ≤ S := by unfold S; linarith only [nd,dn]
  have rad {L : List Block} (ln : L.length ≤ n) : Rad L D ≤ S := by
    unfold Rad S
    linarith only [nd,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ln) dn]
  have out := from_matches p q pos ds pq qp (rad lp) (rad lq)
    (mp pos ds pq qp) (mq pos ds qp pq)
  apply out.trans
  change 3221225473*S ≤ 2^40*(n:ℝ)*D
  unfold S
  linarith only [nd,dn]

end Oct.NearBlocks
#print axioms Oct.NearBlocks.linear
