import OctSoloCorner
import OctFillBest

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

open Oct.LocalBound Metric

variable {a b : Block} {D : ℝ} {s t : Finset Plane} {X Y : Set Plane}

def hd (s t : Finset Plane) := hausdorffDist (↑s : Set Plane) (↑t : Set Plane)

theorem corner_haus (nn : 0 ≤ D) (ab : closeCorners a b D) (ba : closeCorners b a D) :
    hd a.sites b.sites ≤ rho*D := by
  have hr : 0 < rho := zero_lt_one.trans_le rho_one
  by_contra! h
  obtain ⟨u,l,r⟩ := exists_between ((lt_div_iff₀' hr).mpr h)
  have pu := nn.trans_lt l
  have more {a b : Block} (m : closeCorners a b D) : closeCorners a b u := by
    intro j hj
    obtain ⟨w,hw,dw⟩ := m j hj
    exact ⟨w,hw,dw.trans l.le⟩
  have up : hd a.sites b.sites ≤ rho * u :=
    hausdorffDist_le_of_mem_dist (mul_nonneg hr.le pu.le)
      (fun _ hz => at_corners hz pu (more ab) (more ba))
      (fun _ hz => at_corners hz pu (more ba) (more ab))
  exact ((lt_div_iff₀' hr).mp r).not_ge up

theorem drawn (a b : Block) :
    closeCorners a b (hausdorffDist (part a) (part b)) := by
  have m := direct_near (Layout.one a) (Layout.one b)
  rw [← ink_one a,← ink_one b]
  intro j hj
  have site : a.place (fid j) ∈ a.sites :=
    Finset.mem_image.mpr ⟨_,(coded_tip _).mpr ⟨j,by
      simp [tips,corners] at hj ⊢
      omega,rfl⟩,rfl⟩
  have z := m _ ((compact (Layout.one a)).2.2.1 site)
  rw [ink_one b] at z ⊢
  exact z

theorem single_bound (a b : Block) :
    hd a.sites b.sites ≤ rho * hausdorffDist (part a) (part b) :=
  corner_haus hausdorffDist_nonneg (drawn a b)
    (by rw [hausdorffDist_comm]; exact drawn b a)

theorem six (h : Fixed 1 s X) : ∃ a : Block, s = a.sites ∧ X = part a := by
  have six := h.card
  obtain ⟨A,P,hp,rfl⟩ := (every_connected (by omega : 2 ≤ s.card) h.sharp).mp h.opt
  have eq := hp.size.2
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show P.length=1 by omega)
  refine ⟨a,?_,ink_one a⟩
  ext x
  simpa using (hp.tree.cover x)

theorem valid_one : FixedGlobal 1 rho := by
  intro s t X Y p q
  obtain ⟨a,rfl,rfl⟩ := six p
  obtain ⟨b,rfl,rfl⟩ := six q
  exact single_bound a b

end Oct.One
#print axioms Oct.One.valid_one
#print axioms Oct.One.corner_haus
