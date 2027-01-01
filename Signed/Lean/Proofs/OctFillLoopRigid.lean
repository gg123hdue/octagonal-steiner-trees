import OctFillLoopArm

/-! The same unit chain resists addition at every site of any sufficiently
small new block, including the four nonacute choices of attaching site. -/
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

private theorem route_inside {c : Block} {x y : Plane}
    (unit : ∀ a∈P, a.scale=1) (lt : k<1) (path : Route (c::P) k x y)
    (inside : x∈c.sites) : y∈c.sites := by
  induction path with
  | refl => exact inside
  | hop member fee _ finish =>
    rcases List.mem_cons.mp member with rfl|old
    · exact finish
    exact (lt.not_ge ((unit _ old).symm.trans_le fee)).elim
  | trans _ _ l r => exact r (l inside)

/-- The incoming block may share any of its six sites. -/
theorem obstruction {L : List Tile} {W : List (ℕ×ℕ)} (p : Layout s A (L.map Tile.block))
    (old : ∀ z, z∈s ↔ ∃ v∈pts L, z=point16 v)
    (locked : spikes (pts L) (pts L) W) (tight : fence (pts L) (pts L) W)
    (q : Layout t B (a::L.map Tile.block)) (hx : x∈s) (touch : x ∈ a.sites) :
    1/8 < a.scale := by
  by_contra! small
  obtain ⟨v,hv,eq⟩ := (old x).mp hx
  obtain ⟨j,hj,k,hk,one,two,test⟩ := spikes_ok _ locked tight v hv
  obtain ⟨w,mw,foul⟩ := collision small touch eq one two test
  have unit : ∀ b∈L.map Tile.block, b.scale=1 := by
    intro b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    rfl
  have preserve : s ⊆ t := by
    intro y hy
    obtain ⟨b,mb,inside⟩ := (p.tree.cover _).mp hy
    exact q.tree.cover.member (List.mem_cons_of_mem _ mb) inside
  have impossible (i : Example.Pair) (mi : i∈pts L)
      (collision' : dist w (point16 i)<1) (active : unitPair (v-i)) : False := by
    have included := preserve ((old _).mpr ⟨_,mi,rfl⟩)
    have close := q.incidence.paths _ (q.tree.cover.member (show a ∈ a::L.map Tile.block by simp) mw) _ included
    have bad := route_inside unit collision' close mw
    have apart : dist x (point16 i)=1 := by rw [eq];exact unit_dist active
    have short := NearBlocks.part_diam (sites_part a touch) (sites_part a bad)
    linarith only [apart,short,small]
  rcases foul with ⟨m,n⟩|⟨m,n⟩
  · exact impossible _ hj m n
  exact impossible _ hk m n

theorem no_small_extra : ∃ s A P, Layout s A P ∧ P.length=9 ∧ (∀ b∈P, b.scale=1) ∧
    ∀ {t B a}, Layout t B (a::P) → ∀ x∈s, x∈a.sites → 1/8<a.scale := by
  obtain ⟨_,_,lay,members,_⟩ := drawing
  refine ⟨_,_,_,lay,show (band.map Tile.block).length=9 by rfl,?_,?_⟩
  · intro b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    rfl
  intro t B a q x hx hit
  exact obstruction lay members stuck sealed q hx hit

end Loop
end Oct.Fill
#print axioms Oct.Fill.Loop.no_small_extra
