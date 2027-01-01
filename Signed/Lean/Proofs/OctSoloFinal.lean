import OctSoloSimilar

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

variable {a b : Block} {e l s : Bool} {x y z w u : Plane}
    {F : V → V} {D : ℝ}

theorem model_scaled (h : ∀ j < 10, F ((node a e j).pt-z.pt) = (D/320) • readV (sample s j)) :
    aligned F z D a e s := by
  intro i hi
  change F ((node a e i).pt-z.pt) = (D/20) • ((model s).place (fid i)).pt
  rw [model_eq,h i hi]
  simp only [point16]
  module

theorem marked_shift (m : Move F) (pos : 0 < D)
    (h : aligned F z D a e false) (h' : aligned F z D b l true) :
    rho * D ≤ hd a.sites b.sites := by
  have mark := node_tip a e (j:=1) (by decide)
  apply le_of_not_gt
  intro bad
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (show (↑a.sites : Set Plane).Nonempty from ⟨_,mark⟩)
    (show (↑b.sites : Set Plane).Nonempty from ⟨_,left_mark b⟩)
    a.sites.finite_toSet.isBounded b.sites.finite_toSet.isBounded
  obtain ⟨y,hy,lt⟩ := exists_dist_lt_of_hausdorffDist_lt
    (show node a e 1 ∈ (↑a.sites : Set Plane) from mark) bad fin
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (show y ∈ b.sites from hy)
  obtain ⟨i,hi,rfl⟩ := (coded_tip _).mp hp
  have it := tip_index l _ hi
  have n : index l i < 10 := by simp [tips] at it;omega
  have k : b.place (fid i) = node b l (index l i) := by
    rw [node,index_twice l (by simp [tips] at hi;omega)]
  rw [k,scale_dist m pos (h 1 (by decide)) (h' _ n)] at lt
  have up : rho*20 ≤ dist (node (model false) false 1) (node (model true) false (index l i)) :=
    no_cheaper (node_tip right false it)
  linarith only [lt,mul_le_mul_of_nonneg_left up pos.le]

theorem realized (pos : 0 < D) (eq : Canonical a b D) :
    hausdorffDist (part a) (part b) = D ∧ hd a.sites b.sites = rho * D := by
  obtain ⟨z,F,u,v,_,m,p,q⟩ := eq
  have h := model_scaled (s:=false) p
  have h' := model_scaled (s:=true) q
  have up : hausdorffDist (part a) (part b) ≤ D :=
    hausdorffDist_le_of_mem_dist pos.le
      (fun _ hx => near_model m pos h h' hx) (fun _ hx => near_model m pos h' h hx)
  have lo := marked_shift m pos h h'
  have md := single_bound a b
  have rpos : 0 < rho := zero_lt_one.trans_le rho_one
  exact ⟨up.antisymm (le_of_mul_le_mul_left (lo.trans md) rpos),
    (md.trans (mul_le_mul_of_nonneg_left up rpos.le)).antisymm lo⟩

theorem equivalent (pos : 0 < D) :
    (hausdorffDist (part a) (part b) = D ∧ hd a.sites b.sites = rho * D) ↔
    (Canonical a b D ∨ Canonical b a D) := by
  constructor
  · rintro ⟨rfl,eq⟩
    exact forced a b pos eq
  rintro (h|h)
  · exact realized pos h
  obtain ⟨v,e⟩ := realized pos h
  exact ⟨(hausdorffDist_comm).trans v,(hausdorffDist_comm).trans e⟩

theorem equivalent_corners (pos : 0 < D) :
    (closeCorners a b D ∧ closeCorners b a D ∧ rho * D ≤ hd a.sites b.sites) ↔
    (Canonical a b D ∨ Canonical b a D) := by
  constructor
  · rintro ⟨h,k,eq⟩
    exact corner_forced pos h k eq
  intro can
  obtain ⟨d,e⟩ := (equivalent pos).mpr can
  exact ⟨d ▸ drawn a b, (hausdorffDist_comm.trans d) ▸ drawn b a,e.ge⟩

end Oct.One
#print axioms Oct.One.equivalent
#print axioms Oct.One.equivalent_corners
