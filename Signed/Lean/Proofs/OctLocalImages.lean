import OctLocalSharp
import OctProximityLinear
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

variable {k : ℕ} {X Y : Set Plane}

/-- The small-error regime may be tested on the terminals alone. -/
def Spaced (s : Finset Plane) (D : ℝ) :=
  ∀ v ∈ s, ∀ w ∈ s, v ≠ w → 80*D ≤ dist v w

theorem tiny_route (lp : Room P D) {v w : Plane} (way : Route P M v w)
    (small : M < 80*D) : v=w := by
  induction way with
  | refl => rfl
  | hop ma bound _ _ => exact (small.not_ge ((lp _ ma).trans bound)).elim
  | trans _ _ i j => exact i.trans j

theorem intrinsic (h : Incidence s P) : Room P D ↔ Spaced s D := by
  constructor
  · intro lp v mv w mw ne
    exact le_of_not_gt (fun lt => ne (tiny_route lp (h.paths v mv w mw) lt))
  intro m a ma
  have pair : dist (a.place p₀) (a.place p₁) = a.scale := by rw [a.lengths,d01,mul_one]
  have ne : a.place p₀ ≠ a.place p₁ := dist_pos.mp (by rw [pair];exact a.pos)
  rw [← pair]
  exact m _ (h.cover.member ma (Recover.site _ (by simp [Model.six]))) _
    (h.cover.member ma (Recover.site _ (by simp [Model.six]))) ne

/-- Include singleton networks as the zero-block convention. -/
def Eligible (k : ℕ) (s : Finset Plane) (X : Set Plane) :=
  (∃ v : Plane, s={v} ∧ X={v}) ∨ (2 ≤ s.card ∧ s.card ≤ 5*k+1 ∧ Exact s ∧ ConnectedOpt s X)

theorem Eligible.data (p : Eligible k s X) :
    s.Nonempty ∧ (↑s : Set Plane) ⊆ X ∧ IsCompact X := by
  rcases p with ⟨v,rfl,rfl⟩|⟨lo,_,eq,opt⟩
  · exact ⟨singleton_nonempty v,by simp,isCompact_singleton⟩
  exact ⟨Finset.card_pos.mp (by omega),opt.2.1,compact_at_equality lo eq opt⟩

theorem point_cost (p : Eligible k s X) (v : Plane) :
    Metric.hausdorffDist (↑s : Set Plane) {v} ≤ Metric.hausdorffDist X {v} := by
  obtain ⟨⟨w,mw⟩,subX,co⟩ := p.data
  have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (show X.Nonempty from ⟨w,subX mw⟩) (Set.singleton_nonempty v)
    co.isBounded isCompact_singleton.isBounded
  have bound (u : Plane) (mu : u ∈ s) : dist u v ≤ Metric.hausdorffDist X {v} := by
    by_contra! lt
    obtain ⟨y,rfl',hy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (subX mu) lt finite
    rw [Set.mem_singleton_iff.mp rfl'] at hy
    exact (lt_irrefl _ hy).elim
  apply Metric.hausdorffDist_le_of_mem_dist Metric.hausdorffDist_nonneg
  · exact fun u mu => ⟨v,rfl,bound u mu⟩
  intro y my
  obtain rfl := Set.mem_singleton_iff.mp my
  exact ⟨_,mw,by rw [dist_comm];exact bound w mw⟩

theorem lift_bound (p : Eligible k s X) (q : Eligible k t' Y) (m : 1 ≤ M)
    (test : ∀ {A B : Assembly.Matrix} {P Q : List Block}, Layout s A P → Layout t' B Q →
      P.length ≤ k → Q.length ≤ k → X=ink P → Y=ink Q →
      Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane) ≤ M*Metric.hausdorffDist X Y) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane) ≤ M*Metric.hausdorffDist X Y := by
  have scale := le_mul_of_one_le_left (show 0 ≤ Metric.hausdorffDist X Y from Metric.hausdorffDist_nonneg) m
  rcases p with ⟨v,rfl,rfl⟩|⟨lo,hi,xs,cs⟩
  · apply le_trans _ scale
    rw [coe_singleton,Metric.hausdorffDist_comm]
    conv_rhs => rw [Metric.hausdorffDist_comm]
    exact point_cost q v
  rcases q with ⟨v,rfl,rfl⟩|⟨lo',hi',xt,ct⟩
  · rw [coe_singleton]
    exact (point_cost (k:=k) (Or.inr ⟨lo,hi,xs,cs⟩) v).trans scale
  obtain ⟨_,_,a,ex⟩ := (every_connected lo xs).mp cs
  obtain ⟨_,_,b,ey⟩ := (every_connected lo' xt).mp ct
  have hp := a.incidence.rank
  have hq := b.incidence.rank
  exact test a b (by omega) (by omega) ex ey

theorem local_images (p : Eligible k s X) (q : Eligible k t' Y)
    (ps : Spaced s (Metric.hausdorffDist X Y)) (qs : Spaced t' (Metric.hausdorffDist X Y)) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane) ≤
      cap (k/2)*Metric.hausdorffDist X Y := by
  apply lift_bound p q (one_cap _)
  rintro A B P Q a b ha hb rfl rfl
  exact sharp_hausdorff a b ha hb ((intrinsic a.incidence).mpr ps) ((intrinsic b.incidence).mpr qs)

theorem global_images (hk : 1 ≤ k) (p : Eligible k s X) (q : Eligible k t' Y) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane) ≤
      2^16*(k:ℝ)*Metric.hausdorffDist X Y := by
  apply lift_bound p q
  · have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [h]
  rintro A B P Q a b ha hb rfl rfl
  exact NearBlocks.all_linear hk a b ha hb

end Oct.LocalBound
#print axioms Oct.LocalBound.local_images
#print axioms Oct.LocalBound.global_images
