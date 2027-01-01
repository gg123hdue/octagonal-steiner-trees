import OctFillLoopLock

/-! A chord at the two free ends of a nine-block chain forces an
additional equality of bottleneck distances. There is no free tip,
even though the two ends are not identified. -/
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

theorem all_one (p : Layout s A P) (same : ∀ a∈P, a.scale=1) :
    ∀ x∈s, ∀ y∈s, x≠y → level s x y=1 := by
  induction p with
  | one a =>
    intro x mx y my ne
    rw [a.level_eq _ mx _ my,Block.threshold,ite_eq_right ne,same _ (by simp)]
  | @join s l t z A B P Q d p q cost ih jh =>
    have left := ih (fun a ha => same a (List.mem_append_left _ ha))
    have right := jh (fun b hb => same b (List.mem_append_right _ hb))
    have co := d.valid p.tracks q.tracks cost
    intro x mx y my ne
    rcases d.either mx with xl|xr <;> rcases d.either my with yl|yr
    · rw [d.project co _ xl _ yl];exact left _ xl _ yl ne
    · rw [d.cross co _ xl _ yr,d.project co _ xl _ d.both.1,d.flip.project co.flip _ d.both.2 _ yr]
      by_cases atX : x=z
      · subst x;rw [(ultra _).self,right _ d.both.2 _ yr ne,max_eq_right zero_le_one]
      by_cases atY : z=y
      · subst y;rw [(ultra _).self,left _ xl _ d.both.1 ne,max_eq_left zero_le_one]
      rw [left _ xl _ d.both.1 atX,right _ d.both.2 _ yr atY,max_self]
    · rw [(ultra _).symm x y,d.cross co _ yl _ xr,d.project co _ yl _ d.both.1,d.flip.project co.flip _ d.both.2 _ xr]
      by_cases atY : y=z
      · subst y;rw [(ultra _).self,right _ d.both.2 _ xr ne.symm,max_eq_right zero_le_one]
      by_cases atX : z=x
      · subst x;rw [(ultra _).self,left _ yl _ d.both.1 ne.symm,max_eq_left zero_le_one]
      rw [left _ yl _ d.both.1 atY,right _ d.both.2 _ xr atX,max_self]
    rw [d.flip.project co.flip _ xr _ yr];exact right _ xr _ yr ne

theorem no_outlet : ∃ s A P, Layout s A P ∧ P.length=9 ∧ (∀ a∈P, a.scale=1) ∧ ¬Outlet s := by
  obtain ⟨s,A,p,marks,short⟩ := drawing
  have unit : ∀ a∈band.map Tile.block, a.scale=1 := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    rfl
  refine ⟨_,_,_,p,show (band.map Tile.block).length=9 by rfl,unit,?_⟩
  rintro ⟨z,mz,F,mf,stop'⟩
  obtain ⟨v,mv,rfl⟩ := (marks _).mp mz
  obtain ⟨u,w,hit⟩ := guards _ sealed _ mv
  refine stop hit (fun i mi => (marks _).mpr ⟨_,mi,rfl⟩) ?_ mf stop' mz
  intro x hx y hy val
  exact val.trans (all_one p unit x hx y hy (dist_pos.mp (one_pos.trans_eq val.symm))).symm

end Loop
end Oct.Fill
#print axioms Oct.Fill.Loop.no_outlet
