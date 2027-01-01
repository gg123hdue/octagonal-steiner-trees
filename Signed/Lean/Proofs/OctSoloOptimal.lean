import OctSoloGlobal
import OctSoloMatch

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

open Oct.Fill.Loop Oct.LocalBound Metric

theorem no_cheaper {z : Plane} (h : z ∈ right.sites) :
    rho*20 ≤ dist (left.place (fid 1)) z := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨j,hj,rfl⟩ := (coded_tip _).mp hu
  rw [dist_comm,left_eq,right_eq,gap16,show first 1 = 0 by decide +kernel,sub_zero]
  have c := example_all hj
  rw [cost_factor] at c
  linarith only [c]

theorem left_mark (a : Block) : a.place (fid 1) ∈ a.sites :=
  Finset.mem_image.mpr ⟨_,(coded_tip _).mpr ⟨1,by decide,rfl⟩,rfl⟩

theorem model_marked : rho*20 ≤ hd left.sites right.sites := by
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (show (↑left.sites : Set Plane).Nonempty from ⟨_,left_mark left⟩)
    (show (↑right.sites : Set Plane).Nonempty from ⟨_,left_mark right⟩)
    left.sites.finite_toSet.isBounded right.sites.finite_toSet.isBounded
  by_contra! low
  obtain ⟨z,hz,lt⟩ := exists_dist_lt_of_hausdorffDist_lt
    (show left.place (fid 1) ∈ (↑left.sites : Set Plane) from left_mark left) low fin
  exact lt.not_ge (no_cheaper hz)

theorem attained :
    hausdorffDist (part left) (part right) = 20 ∧ hd left.sites right.sites = rho*20 := by
  have up : hausdorffDist (part left) (part right) ≤ 20 :=
    hausdorffDist_le_of_mem_dist (by norm_num : (0:ℝ)≤20)
      (fun _ hz => reach false hz) (fun _ hz => reach true hz)
  have h := single_bound left right
  have pos : 0 < rho := zero_lt_one.trans_le rho_one
  exact ⟨up.antisymm (le_of_mul_le_mul_left (model_marked.trans h) pos),
    (h.trans (mul_le_mul_of_nonneg_left up pos.le)).antisymm model_marked⟩

theorem exact_one : SameSizeBest 1 = rho ∧ Best 1 = rho := by
  have c := fixed_global_least (k:=1) le_rfl
  have valid : FixedGlobal 1 (SameSizeBest 1) := c.1
  have h := valid (fixed_layout (Layout.one left) rfl) (fixed_layout (Layout.one right) rfl)
  rw [ink_one,ink_one,attained.1] at h
  have v : SameSizeBest 1 = rho :=
    (c.2 valid_one).antisymm (le_of_mul_le_mul_right (model_marked.trans h) (by norm_num))
  exact ⟨v,(same_small le_rfl (by decide)).symm.trans v⟩

end Oct.One
#print axioms Oct.One.attained
#print axioms Oct.One.exact_one
