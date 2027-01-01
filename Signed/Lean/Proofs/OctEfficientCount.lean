import OctEfficientSample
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

def Count (Q : List Block) (D : ℝ) :=
  (Q.toFinset.filter (fun b => b.scale ≤ 4*r/3*D)).card

theorem count_bound : Count Q D ≤ Q.length :=
  le_trans (card_filter_le _ _) Q.toFinset_card_le

theorem count_cover (p : Layout s A P) (pq : Near P Q D) (qp : Near Q P D)
    (hd : 0 < D) (num : Count Q D ≤ n) (space : (11/2*(n:ℝ))*D ≤ S) :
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
  have noHigh (i : Fin (n+1)) : (block i).scale ≤ 64*D := by
    have u := budget i
    by_contra! large
    exact (bad (tick i) u.1 u.2 _ (present i) large _ (inside i)).not_ge (cost i)
  have small (i : Fin (n+1)) : Slim (block i) d D := by
    have u := budget i
    exact slim p qp hd ray nd hl (present i) (inside i) (noHigh i) (cost i) (by linarith) (by linarith)
  have tiny (i : Fin (n+1)) : (block i).scale ≤ 4*r/3*D := by
    have u := budget i
    exact thin p qp hd ray nd hl (present i) (inside i) (noHigh i) (cost i) (by linarith) (by linarith)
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
  let f : Fin (n+1) → ↥(Q.toFinset.filter (fun b => b.scale ≤ 4*r/3*D)) := fun i =>
    ⟨block i,mem_filter.mpr ⟨List.mem_toFinset.mpr (present i),tiny i⟩⟩
  have inject : Function.Injective f := fun _ _ e => uniq (congrArg Subtype.val e)
  have cnt := Fintype.card_le_of_injective _ inject
  rw [Fintype.card_fin,Fintype.card_coe] at cnt
  unfold Count at num
  omega


variable {M : ℝ}
theorem cluster_cover (p : Layout s A P) (q : Layout t B Q) (pq : Near P Q D) (qp : Near Q P D)
    (hd : 0<D) (space : 0 ≤ M) (width : M+446/100*D < S)
    (cluster : BoundedSteps t D M) : Covers P Q D S := by
  intro x d l k ray nd hl lo hi
  by_contra! bad
  have cover (i : ℝ) (start : k ≤ i) (finish : i ≤ k+S) :
      ∃ y ∈ t, dist (go x d i) y ≤ 223/100*D := by
    obtain ⟨z,mz,c⟩ := pq _ (on_rail ray hl (by linarith : 0≤ i) (by linarith))
    obtain ⟨b,mb,hit⟩ := ink_cloud.mp mz
    have scale : b.scale ≤ 64*D := by
      by_contra! large
      exact (bad i start finish b mb large z hit).not_ge c
    have cap := thin p qp hd ray nd hl mb hit scale c (by linarith) (by linarith)
    obtain ⟨y,my,cost⟩ := thin_charge hd cap c hit
    exact ⟨_,q.tree.cover.member mb my,cost⟩
  have stop := walk_bound cluster hd nd (by linarith : k<k+S) cover
  linarith only [stop,width,hd]

end Oct.Narrow.Efficient
#print axioms Oct.Narrow.Efficient.count_cover
#print axioms Oct.Narrow.Efficient.cluster_cover
