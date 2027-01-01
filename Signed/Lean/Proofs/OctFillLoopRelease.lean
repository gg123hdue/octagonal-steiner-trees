import OctFillLoopRigid
import OctFillLone
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Fill
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.GridProof Oct.Proximity Oct.Model Oct.Switch

variable {F : V → V} {C U : Finset Grid} {i j : Grid}

namespace Loop
open Oct.Example

def headEight := band.take 8
def leaf : Tile := ⟨((16,24),(16,-8)),6,false⟩
def tailAudit (x : Pair) (i : ℕ) : Bool :=
  decide (x=leaf.point 0) || decide (i=0) || (decide (i=5) && decide (x=0)) ||
    above (sint 16001) (timesV (sint 1000) (x-leaf.point i))

theorem tested : check headEight && decide (leaf.point 0 ∈ pts headEight)
    && (pts headEight).all (fun x => tips.all (tailAudit x)) := by decide +kernel

theorem lone_tail {m : ℕ} (hm : 9≤m) (p : Layout s A (band.map Tile.block))
    (marks : ∀ x, x∈s ↔ ∃ v ∈ pts band, x=point16 v) :
    Approx s (band.map Tile.block) m := by
  have ok := tested
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨old,K,q,sites,cost⟩ := sound ok.1.1
  have tip : leaf.block.place p₀ = point16 (leaf.point 0) := leaf.point_ok (by decide) 0
  have root : leaf.block.place p₀ ∈ old := (sites _).mpr ⟨_,ok.1.2,tip⟩
  have lt : leaf.face<8 := by decide
  have tail : band=headEight++[leaf] := by rfl
  have cover : s=old ∪ leaf.block.sites := by
    ext x
    rw [marks,mem_union,sites,leaf.mark_ok lt,tail,pts,List.flatMap_append,List.flatMap_singleton]
    simp only [List.mem_append,or_and_right,exists_or,pts]
  have strict (x : Plane) (hx : x∈old) (nx : x≠leaf.block.place p₀) (i : Plane)
      (hi : i∈Model.six) (nz : i ≠ p₀) :
      (i=p₅ ∧ x=point16 0) ∨ 1 < dist x (leaf.block.place i) := by
    obtain ⟨v,mv,rfl⟩ := (sites _).mp hx
    rw [check_terminals,coded_tip] at hi
    obtain ⟨j,mj,rfl⟩ := hi
    have got := List.all_eq_true.mp (List.all_eq_true.mp ok.2 _ mv) _ mj
    simp only [tailAudit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at got
    rcases got with ((at0|head)|⟨rfl,rfl⟩)|far
    · exact (nx (tip.trans (congrArg point16 at0.symm)).symm).elim
    · exact (nz (congrArg fid head)).elim
    · exact .inl ⟨rfl,rfl⟩
    have bill := above_sound far
    rw [read_times,val_int,N_smul,abs_of_pos (by norm_num),val_int] at bill
    right
    rw [leaf.point_ok lt,gap16];norm_num at bill;linarith only [bill]
  have e : Coherent old K leaf.block := by
    intro x hx ne i hi nz
    have upper := max_le (cost _ hx _ root) (show leaf.block.scale ≤ 1 from le_rfl)
    apply upper.trans
    rcases strict _ hx ne _ hi nz with ⟨rfl,rfl⟩|far
    · rw [show leaf.block.place p₅=point16 (leaf.point 5) from leaf.point_ok lt 5]
      exact dist_bound (by decide +kernel : above (sint 16) (0-leaf.point 5))
    exact far.le
  have one : Lone old K leaf.block := by
    refine ⟨point16 0,?_⟩
    intro x hx ne i hi nz l
    refine (strict x hx ne i hi nz).resolve_right ?_
    exact not_lt.mpr (l.symm.trans_le (max_le (cost _ hx _ root) le_rfl))
  rw [cover,tail,List.map_append,List.map_singleton] at p ⊢
  exact lone_pair q root e p one (by change 9≤m;exact hm)

end Loop
end Oct.Fill
#print axioms Oct.Fill.Loop.lone_tail
