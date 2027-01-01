import OctNarrowStrip

/-! A row of n+1 equally spaced probes detects a large witness. A small
block in the tube cannot serve two probes, so no global diameter of a
cluster of short blocks is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Narrow
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Proximity Oct.NearBlocks Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w h : V} {m : ℝ}


variable {n : ℕ}

def RodSurvey (P Q : List Block) (D S : ℝ) : Prop :=
  ∀ {x : Plane} {d : V} {l k : ℝ}, Shot P x d l → N d=1 → 0<l →
    49*D < k → 49*D+S < l-k →
      ∃ b ∈ Q, 64*D < b.scale ∧ ∃ y ∈ part b, dist (go x d k) y ≤ S ∧ k-D ≤ dist x y

theorem survey_rod (p : Layout s A P) (pq : Near P Q D) (qp : Near Q P D)
    (hd : 0 < D) (num : Q.length ≤ n) (space : (19*(n:ℝ)+1)*D ≤ S) :
    RodSurvey P Q D S := by
  intro x d l k ray nd hl lo hi
  let tick (i : Fin (n+1)) := k+19*(i.val:ℝ)*D
  have budget (i : Fin (n+1)) : k ≤ tick i ∧ tick i+D ≤ k+S := by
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
  have small (i : Fin (n+1)) : (block i).scale ≤ 6*D := by
    have u := budget i
    apply tube_small p qp hd ray nd hl (present i) (inside i) _ (cost i) (by linarith) (by linarith)
    by_contra! large
    have dist0 := dist_triangle (go x d k) (go x d (tick i)) (spot i)
    rw [go_gap x nd,abs_of_nonpos (sub_nonpos.mpr u.1)] at dist0
    have extra : k-D ≤ dist x (spot i) := by
      have h := dist_triangle_right x (go x d (tick i)) (spot i)
      rw [dist_comm x (go x d (tick i)),go_dist x nd (by linarith : 0≤ tick i)] at h
      linarith only [h,cost i,u.1]
    exact extra.not_gt (bad _ (present i) large _ (inside i) (by linarith only [dist0,cost i,u.2]))
  have uniq : Function.Injective block := by
    suffices ord : ∀ i j, i<j → block i ≠ block j by
      intro i j e
      rcases lt_trichotomy i j with g|g|g
      · exact (ord _ _ g e).elim
      · exact g
      exact (ord _ _ g e.symm).elim
    intro i j lt same
    have lim := short_cluster (inside i) (show spot j ∈ part (block i) by rw [same];exact inside j)
      (cost i) (cost j) hd (small i)
    rw [go_gap x nd] at lim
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

theorem probe_edge (w : RodSurvey P Q D S) (ray : Shot P x d l) (nd : N d=1) (hl : 0<l)
    (lo : 49*D < k) (hi : 49*D+S < l-k) :
    ∃ a ∈ Q, 64*D<a.scale ∧ ∃ y d1 l1 k1, hub a (go y d1 l1) ∧ Link a y (go y d1 l1) ∧
      Compass d1 ∧ N d1=1 ∧ 0 < l1 ∧ 0≤k1 ∧ k1≤l1 ∧ dist (go x d k) (go y d1 k1) ≤ S ∧ k-D ≤ dist x (go y d1 k1) := by
  obtain ⟨a,ma,c,y,hy,v⟩ := w ray nd hl lo hi
  rw [← ink_one] at hy
  obtain ⟨b,mb,i,f,ll,t,g,h,u,n,r,a',b',eq⟩ := edge_oriented hy
  obtain rfl := List.mem_singleton.mp mb
  rw [eq] at v
  exact ⟨_,ma,c,i,f,ll,t,g,h,u,n,r,a',b',v⟩


end Oct.Narrow
#print axioms Oct.Narrow.survey_rod
