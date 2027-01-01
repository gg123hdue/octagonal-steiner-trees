import OctAlignedGap
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Proximity
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w h : V} {m : ℝ}

open Oct.Model

def actualHubs (P : List Block) : Finset Plane :=
  P.toFinset.biUnion (fun a => Firm.nodes.image a.place)

theorem hub_named : x ∈ Firm.nodes.image a.place ↔ hub a x := by
  simp only [Firm.nodes,image_insert,image_singleton,mem_insert,mem_singleton,hub]

theorem actualHubs_iff : x ∈ actualHubs P ↔ Hub P x := by
  simp only [actualHubs,mem_biUnion,hub_named,List.mem_toFinset,Hub]

theorem hub_position (v : hub a x) : x ∈ part a := by
  obtain ⟨_,_,_,_,fr⟩ := v.frame
  exact fr.axis.here

theorem four_hubs : Firm.nodes.card = 4 := by
  have n01 : J₀ ≠ J₁ := by
    intro e
    have ne := congrArg (fun p : Plane => p.pt.2) e
    simp [J₀,J₁,Model.w] at ne
    linarith only [ne,r_lo]
  have n02 : J₀ ≠ J₂ := by
    intro e
    have ne := congrArg (fun p : Plane => p.pt.2) e
    simp [J₀,J₁,J₂,Model.w] at ne
    linarith only [ne,r_lo]
  have n03 : J₀ ≠ J₃ := by
    intro e
    have ne := congrArg (fun p : Plane => p.pt.2) e
    simp [J₀,J₁,J₂,J₃,Model.w] at ne
    linarith only [ne,r_lo]
  have n12 : J₁ ≠ J₂ := by
    intro e
    have ne := congrArg (fun p : Plane => p.pt.2) e
    simp [J₀,J₁,J₂,Model.w] at ne
  have n13 : J₁ ≠ J₃ := by
    intro e
    have ne := congrArg (fun p : Plane => p.pt.2) e
    simp [J₀,J₁,J₂,J₃,Model.w] at ne
    linarith only [ne,r_lo]
  have n23 : J₂ ≠ J₃ := by
    intro e
    have ne := congrArg (fun p : Plane => p.pt.2) e
    simp [J₀,J₁,J₂,J₃,Model.w] at ne
    linarith only [ne,r_lo]
  simp [Firm.nodes,n01,n02,n03,n12,n13,n23]

theorem hub_count (p : Layout s A P) : (actualHubs P).card = 4*P.length := by
  have split : (↑P.toFinset : Set Block).PairwiseDisjoint (fun a => Firm.nodes.image a.place) := by
    intro a ma b mb ne
    apply Finset.disjoint_left.mpr
    intro x ha hb
    have i := hub_named.mp ha
    have j := hub_named.mp hb
    exact ne (i.unique p (List.mem_toFinset.mp ma) (hub_position i) (List.mem_toFinset.mp mb) (hub_position j))
  unfold actualHubs
  rw [card_biUnion split]
  simp only [card_image_of_injective _ (Block.inj _),four_hubs,sum_const,nsmul_eq_mul,
    List.toFinset_card_of_nodup p.nodup,Nat.cast_id,mul_comm]

end Oct.Proximity
