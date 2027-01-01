import OctWidthTick
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Narrow.Width
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Proximity Oct.NearBlocks Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w h : V} {m : ℝ}


variable {n : ℕ}

open Oct.Model Metric

def Covers (P Q : List Block) (D T : ℝ) : Prop :=
  ∀ {x : Plane} {d : V} {l k : ℝ}, Shot P x d l → N d=1 → 0<l →
    49*D < k → 49*D+T < l-k →
      ∃ j, k ≤ j ∧ j ≤ k+T ∧ ∃ b ∈ Q, 64*D < b.scale ∧ ∃ y ∈ part b, dist (go x d j) y ≤ D

theorem survey_count (p : Layout s A P) (pq : Near P Q D) (qp : Near Q P D)
    (hd : 0 < D) (num : Q.length ≤ n) (space : (11/2*(n:ℝ))*D ≤ S) :
    Covers P Q D S := by
  intro x d l k ray nd hl lo hi
  let tick (i : Fin (n+1)) := k+11/2*(i.val:ℝ)*D
  have budget (i : Fin (n+1)) : k ≤ tick i ∧ tick i ≤ k+S := by
    have u : (i.val:ℝ) ≤ n := by exact_mod_cast (show i.val ≤ n by omega)
    unfold tick
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    linarith only [space,mul_le_mul_of_nonneg_right u hd.le]
  have near (i : Fin (n+1)) : ∃ b ∈ Q, ∃ y ∈ part b, dist (go x d (tick i)) y ≤ D := by
    have g := budget i
    obtain ⟨w,mw,c⟩ := pq _ (on_rail ray hl (by linarith : 0≤ tick i) (by linarith))
    obtain ⟨b,mb,u⟩ := ink_cloud.mp mw
    exact ⟨_,mb,_,u,c⟩
  choose block present spot inside cost using near
  by_contra! bad
  have small (i : Fin (n+1)) : Slim (block i) d D := by
    have u := budget i
    apply slim p qp hd ray nd hl (present i) (inside i) _ (cost i) (by linarith) (by linarith)
    by_contra! large
    exact (bad (tick i) u.1 u.2 _ (present i) large _ (inside i)).not_ge (cost i)
  have uniq : Function.Injective block := by
    suffices ord : ∀ i j, i<j → block i ≠ block j by
      intro i j e
      rcases lt_trichotomy i j with g|g|g
      · exact (ord _ _ g e).elim
      · exact g
      exact (ord _ _ g e.symm).elim
    intro i j lt same
    have lim := budget_tick (small i) (compass_shot ray nd hl) nd (inside i) (show spot j ∈ part (block i) by rw [same];exact inside j)
      (cost i) (cost j)
    have price := (abs_lt.mp lim).1
    have step : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
    unfold tick at price
    linarith only [price,mul_le_mul_of_nonneg_right step hd.le]
  let f : Fin (n+1) → ↥Q.toFinset := fun i => ⟨block i,List.mem_toFinset.mpr (present i)⟩
  have inject : Function.Injective f := fun _ _ e => uniq (congrArg Subtype.val e)
  have cnt := Fintype.card_le_of_injective _ inject
  rw [Fintype.card_fin,Fintype.card_coe] at cnt
  have rest := Q.toFinset_card_le
  omega

end Oct.Narrow.Width
#print axioms Oct.Narrow.Width.survey_count
