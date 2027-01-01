import OctNarrowClose
import OctLocalSharp
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Oct.Narrow
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
variable {s t l r' : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {D R : ℝ}

open Oct.Proximity Oct.NearBlocks
local notation "V" => ℝ × ℝ
variable {S k l m i : ℝ} {d f g : V} {w z' : Plane}


theorem rod_terminal (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D) (ds : 38*D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (pr : RodSurvey P Q D S) (qr : RodSurvey Q P D S)
    (hx : x ∈ s) :
    ∃ y ∈ t, dist x y ≤ 209*S := by
  obtain ⟨w,hw,low⟩ := pq x ((compact p).2.2.1 hx)
  obtain ⟨a,ma,ha⟩ := ink_cloud.mp hw
  by_cases large : 321*S < a.scale
  · obtain ⟨v,hv,e⟩ := rod_part p qr pr q hd ds qp pq ma large ha hx (by rw [dist_comm];exact low)
    exact ⟨v,q.tree.cover.member ma hv,by rw [dist_comm];linarith only [e,hd,ds]⟩
  obtain ⟨v,hv,d⟩ := short_site ha
  exact ⟨v,q.tree.cover.member ma hv,by linarith only [low,ds,large,d,hd,dist_triangle x w v]⟩

theorem single_small {P Q : List Block} (p : Layout s A P) (q : Layout t B Q)
    (hd : 0 < D) (qp : Near Q P D) (one : P.length ≤ 1) (fail : ¬Room P D) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ 321*D := by
  have small : ∀ b ∈ P, b.scale ≤ 80*D := by
    unfold Room at fail
    push Not at fail
    obtain ⟨a,ma,lo⟩ := fail
    intro b mb
    have eq : b=a := by
      cases P with
      | nil => simp at ma
      | cons c L =>
        have l : L=[] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at one;omega)
        subst L
        exact (List.mem_singleton.mp mb).trans (List.mem_singleton.mp ma).symm
    exact eq.symm ▸ lo.le
  have dist0 (x : Plane) (hx : x ∈ s) (y : Plane) (hy : y ∈ t) : dist x y ≤ 321*D := by
    obtain ⟨z,hz,c⟩ := qp y ((compact q).2.2.1 hy)
    have e := small_diam p small ((compact p).2.2.1 hx) hz
    have nn : (P.length:ℝ) ≤ 1 := by exact_mod_cast one
    linarith only [e,c,dist_triangle_right x y z,mul_le_mul_of_nonneg_right nn hd.le]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by have := Images.two p;omega : 0<s.card)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by have := Images.two q;omega : 0<t.card)
  exact Metric.hausdorffDist_le_of_mem_dist (by linarith : 0 ≤ 321*D)
    (fun _ hu => ⟨_,hy,dist0 _ hu _ hy⟩) (fun z hz => ⟨_,hx,by rw [dist_comm];exact dist0 _ hx z hz⟩)

/-- Uniform recovery from ink using a row of straight-rod probes. -/
theorem narrow_all {n : ℕ} (hn : 1 ≤ n) (p : Layout s A P) (q : Layout t B Q)
    (lp : P.length ≤ n) (lq : Q.length ≤ n) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
      4096*(n : ℝ)*Metric.hausdorffDist (ink P) (ink Q) := by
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
  change _ ≤ 4096*(n:ℝ)*D
  by_cases one : n = 1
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
  let S := (19*(n:ℝ)+1)*D
  have nd : 2*D ≤ n*D := mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ n by omega)) dn
  have ds : 38*D ≤ S := by unfold S;linarith only [nd,dn]
  have pr : RodSurvey P Q D S := survey_rod p pq qp pos lq (S:=S) le_rfl
  have qr : RodSurvey Q P D S := survey_rod q qp pq pos lp (S:=S) le_rfl
  have out : Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ 209*S :=
    Metric.hausdorffDist_le_of_mem_dist (by linarith only [ds,pos])
      (fun _ hx => rod_terminal p q pos ds pq qp pr qr hx)
      (fun _ hy => rod_terminal q p pos ds qp pq qr pr hy)
  apply out.trans
  unfold S
  linarith only [nd,dn]

/-- Recovery for any two sharp terminal sets and any two connected
minimizing sets. Neither drawing nor a correspondence is specified. -/
theorem narrow_images {n : ℕ} (hn : 1 ≤ n)
    {X Y : Set Plane} (lo : 2 ≤ s.card) (lo' : 2 ≤ t.card)
    (hi : s.card ≤ 5*n+1) (hi' : t.card ≤ 5*n+1)
    (xs : Exact s) (xt : Exact t) (cs : ConnectedOpt s X) (ct : ConnectedOpt t Y) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
      4096*(n : ℝ)*Metric.hausdorffDist X Y := by
  obtain ⟨_,_,p,rfl⟩ := (every_connected lo xs).mp cs
  obtain ⟨_,_,q,rfl⟩ := (every_connected lo' xt).mp ct
  have hp := p.incidence.rank
  have hq := q.incidence.rank
  exact narrow_all hn p q (by omega) (by omega)

end Oct.Narrow
#print axioms Oct.Narrow.narrow_images


#print axioms Oct.Narrow.narrow_all


