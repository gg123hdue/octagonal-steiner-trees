import OctProximityLinearEnd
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

theorem survey_nearest (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D) (ds : 256*D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (pr : Rad P D ≤ S) (qr : Rad Q D ≤ S)
    (hx : x ∈ s) :
    ∃ y ∈ t, dist x y ≤ 241*S := by
  have pos : 0 < S := by linarith
  have x' : x ∈ ink P := (compact p).2.2.1 hx
  obtain ⟨w,hw,low⟩ := pq x x'
  have n : t.Nonempty := Finset.card_pos.mp (by have := Images.two q; omega)
  obtain ⟨y,hy⟩ := n
  have y' : y ∈ ink Q := (compact q).2.2.1 hy
  by_cases lp : ∃ b ∈ P, 64*D < b.scale
  · obtain ⟨a,ma,ha⟩ := ink_cloud.mp hw
    by_cases huge : 321*S < a.scale
    · have lq : ∃ c ∈ Q, 64*D < c.scale := ⟨a,ma,by linarith only [huge,ds,hd]⟩
      obtain ⟨v,hv,e⟩ := linear_part p (get_survey p hd qp lp pr) (get_survey q hd pq lq qr)
        q hd ds qp pq ma huge ha hx (by rw [dist_comm];exact low)
      exact ⟨v,q.tree.cover.member ma hv,by rw [dist_comm]; linarith only [e,pos,ds]⟩
    obtain ⟨v,hv,d⟩ := close_site ha
    exact ⟨v,q.tree.cover.member ma hv,by linarith only [low,ds,huge,d,pos,dist_triangle x w v]⟩
  obtain ⟨v,hv,e⟩ := qp y y'
  have d := get_small p lp pr x' hv (z:=y) (by rw [dist_comm];exact e)
  exact ⟨y,hy,by linarith only [pos,d]⟩

theorem survey_bound (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D) (ds : 256*D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (pr : Rad P D ≤ S) (qr : Rad Q D ≤ S) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ 241*S :=
  Metric.hausdorffDist_le_of_mem_dist (by linarith only [ds,hd])
    (fun _ hx => survey_nearest p q hd ds pq qp pr qr hx)
    (fun _ hy => survey_nearest q p hd ds qp pq qr pr hy)

theorem all_linear {n : ℕ} (hn : 1 ≤ n) (p : Layout s A P) (q : Layout t B Q)
    (lp : P.length ≤ n) (lq : Q.length ≤ n) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
      2^16*(n : ℝ)*Metric.hausdorffDist (ink P) (ink Q) := by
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
  have ds : 256*D ≤ S := by unfold S; linarith only [nd,dn]
  have rad {L : List Block} (ln : L.length ≤ n) : Rad L D ≤ S := by
    unfold Rad S
    linarith only [nd,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ln) dn]
  have out := survey_bound p q pos ds pq qp (rad lp) (rad lq)

  apply out.trans
  change 241*S ≤ 2^16*(n:ℝ)*D
  unfold S
  linarith only [nd,dn]

/-- Recovery for any two sharp terminal sets and any two connected
minimizing sets. Neither drawing nor a correspondence is specified. -/
theorem linear_images {n : ℕ} (hn : 1 ≤ n)
    {X Y : Set Plane} (lo : 2 ≤ s.card) (lo' : 2 ≤ t.card)
    (hi : s.card ≤ 5*n+1) (hi' : t.card ≤ 5*n+1)
    (xs : Exact s) (xt : Exact t) (cs : ConnectedOpt s X) (ct : ConnectedOpt t Y) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
      2^16*(n : ℝ)*Metric.hausdorffDist X Y := by
  obtain ⟨_,_,p,rfl⟩ := (every_connected lo xs).mp cs
  obtain ⟨_,_,q,rfl⟩ := (every_connected lo' xt).mp ct
  have hp := p.incidence.rank
  have hq := q.incidence.rank
  exact all_linear hn p q (by omega) (by omega)

end Oct.NearBlocks
#print axioms Oct.NearBlocks.linear_images


#print axioms Oct.NearBlocks.all_linear
