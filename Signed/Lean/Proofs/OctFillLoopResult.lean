import OctFillLoopRelease

/-! Quantitative obstruction for any order of the extended list.
The same example is approachable after a small deformation. -/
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

theorem must_meet (p : Layout s A P) (q : Layout t B Q) (add : Q.Perm (a::P)) :
    ∃ x∈s, x∈a.sites := by
  have united : t=s∪a.sites := by
    ext y
    rw [q.tree.cover y,mem_union,p.tree.cover y]
    simp only [add.mem_iff,List.mem_cons,or_and_right,exists_or,exists_eq_left,or_comm]
  have old := p.size.2
  have add' := q.size.2
  rw [add.length_eq,List.length_cons,united] at add'
  have occupied : 0 < (s∩a.sites).card := by
    have n := card_union_add_card_inter s a.sites
    have c := a.card
    omega
  obtain ⟨x,hx⟩ := card_pos.mp occupied
  exact ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩

theorem cannot_insert (p : Layout s A (band.map Tile.block))
    (sites : ∀ z, z∈s ↔ ∃ v∈pts band, z=point16 v)
    (q : Layout t B Q) (add : Q.Perm (a::band.map Tile.block)) : 1/8<a.scale := by
  obtain ⟨x,hx,tip⟩ := must_meet p q add
  by_contra! small
  obtain ⟨v,hv,eq⟩ := (sites x).mp hx
  obtain ⟨j,hj,k,hk,one,two,test⟩ := spikes_ok _ stuck sealed v hv
  obtain ⟨w,mw,foul⟩ := collision small tip eq one two test
  have cover := q.tree.cover.exchange add
  have keep : s ⊆ t := by
    intro y hy
    obtain ⟨b,mb,inside⟩ := (p.tree.cover _).mp hy
    exact cover.member (List.mem_cons_of_mem _ mb) inside
  have close (y : Plane) (my : y ∈ t) (fee : dist w y < 1) : y∈a.sites := by
    have path := q.incidence.paths _ (cover.member (show a ∈ a::band.map Tile.block by simp) mw) _ my
    have split {u v : Plane} (path : Route Q (dist w y) u v) (inside : u ∈ a.sites) : v ∈ a.sites := by
      induction path with
      | refl => exact inside
      | @hop _ _ b mb bid _ last =>
        rcases List.mem_cons.mp (add.mem_iff.mp mb) with rfl|old
        · exact last
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp old
        exact (fee.not_ge bid).elim
      | trans _ _ l r => exact r (l inside)
    exact split path mw
  have impossible (i : Example.Pair) (mi : i∈pts band) (hit : dist w (point16 i)<1)
      (unit : unitPair (v-i)) : False := by
    have bad := close _ (keep ((sites _).mpr ⟨_,mi,rfl⟩)) hit
    have apart : dist x (point16 i)=1 := by rw [eq];exact unit_dist unit
    have short := NearBlocks.part_diam (sites_part a tip) (sites_part a bad)
    linarith only [apart,short,small]
  rcases foul with ⟨m,n⟩|⟨m,n⟩
  · exact impossible _ hj m n
  exact impossible _ hk m n

/-- Direct extension and metric approximation differ, already for nine unit
blocks. The latter holds with the old lengths and drawings approached jointly. -/
theorem obstruction_and_release :
    ∃ s A P, Layout s A P ∧ P.length=9 ∧ (∀ b∈P, b.scale=1) ∧ ¬Outlet s ∧
      (∀ {t B Q a}, Layout t B Q → Q.Perm (a::P) → 1/8 < a.scale) ∧
      ∀ m : ℕ, 9≤m → Approx s P m := by
  obtain ⟨s,A,lay,marks,_⟩ := drawing
  have unit : ∀ a∈band.map Tile.block, a.scale=1 := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    rfl
  refine ⟨_,_,_,lay,show (band.map Tile.block).length=9 by rfl,unit,?_,?_,fun _ hm => lone_tail hm lay marks⟩
  · rintro ⟨z,mz,F,mf,stop'⟩
    obtain ⟨v,mv,rfl⟩ := (marks _).mp mz
    obtain ⟨u,w,hit⟩ := guards _ sealed _ mv
    refine stop hit (fun i mi => (marks _).mpr ⟨_,mi,rfl⟩) ?_ mf stop' mz
    intro x hx y hy val
    exact val.trans (all_one lay unit x hx y hy (dist_pos.mp (one_pos.trans_eq val.symm))).symm
  intro _ _ _ _ q perm
  exact cannot_insert lay marks q perm

end Loop
end Oct.Fill
#print axioms Oct.Fill.Loop.obstruction_and_release
