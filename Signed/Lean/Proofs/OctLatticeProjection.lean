import OctLatticeDrawn

/-!
Comparison of lifted directions with their actual facewise projections.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset
open Wind hiding count

namespace Developed

variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}
    (U : Developed D p) (g : U.Lens) {x y z : Point D} {a : Face D}

def dev (x : Point D) := (develop D (aligned U.chart.reversed p) x).pt
def output (x : Point D) := Wind.compare U.listing x

theorem reflect_sum (b : Bool) (f : V → Vec) (m : Finset V) :
    reflect b (∑ i ∈ m, f i) = ∑ i ∈ m, reflect b (f i) := by
  induction m using Finset.induction_on with
  | empty => cases b <;> simp [reflect,mirror]
  | @insert i m hi ih => rw [sum_insert hi,reflect_add,ih,sum_insert hi]

theorem dev_raw (x : Point D) :
    U.dev x = reflect U.chart.reversed (develop D p x).pt := by
  unfold dev develop evaluate
  change ∑ i ∈ vertices D, x.val i • reflect U.chart.reversed (p i).pt = _
  rw [reflect_sum]
  exact sum_congr rfl (fun i _ => (reflect_smul _ _ _).symm)

theorem dev_mark (i : Label D) : U.dev (asPoint D i) = U.source i.val :=
  congrArg Plane.pt (develop_vertex _ _)

theorem output_mark (i : Label D) : U.output (asPoint D i) = U.target i.val :=
  compare_vertex _ _

theorem output_injective (d : Polygon D) : Function.Injective U.output :=
  compare_injective U.listing d U.reg U.ccw

theorem output_high {i : Label D} (h : x ≠ asPoint D i) :
    high (U.listing.index i.val) (U.output x) := compare_high _ _ _ h

theorem map_one (hx : x ∈ panel D a) {i : V} (hi : i ∈ a.val) :
    g.lift a.val (U.dev x-U.source i) = U.output x-U.target i := by
  obtain ⟨j,k,_,e⟩ := ordered_panel U.reg hi
  have n := U.reg.size _ a.property
  have s := point_in_angle (p:=aligned U.chart.reversed p) hx e n
  have t := point_in_angle (p:=fun i => ⟨U.target i⟩) hx e n
  change U.dev x-U.source i =
    x.val j • (U.source j-U.source i) + x.val k • (U.source k-U.source i) at s
  change U.output x-U.target i =
    x.val j • (U.target j-U.target i) + x.val k • (U.target k-U.target i) at t
  have hj : j ∈ a.val := by rw [e]; simp
  have hk : k ∈ a.val := by rw [e]; simp
  rw [s,t,Gauge.lift,(g.linear _).1,(g.linear _).2,(g.linear _).2,
    g.fit _ a.property i hi j hj,g.fit _ a.property i hi k hk]

theorem map_diff (hx : x ∈ panel D a) (hy : y ∈ panel D a) :
    g.lift a.val (U.dev y-U.dev x) = U.output y-U.output x := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < a.val.card by rw [U.reg.size _ a.property];decide)
  rw [← sub_sub_sub_cancel_right (U.dev y) (U.dev x) (U.source i),
      ← sub_sub_sub_cancel_right (U.output y) (U.output x) (U.target i)]
  rw [sub_eq_add_neg,Gauge.lift,(g.linear _).1,Map.neg,
      ← U.map_one g hy hi,← U.map_one g hx hi,sub_eq_add_neg]
  rfl

theorem map_direction {l : ℝ} {v : Vec} (hx : x ∈ panel D a) (hy : y ∈ panel D a)
    (h : U.dev y-U.dev x = l • v) :
    U.output y-U.output x = l • g.lift a.val v := by
  rw [← U.map_diff g hx hy,h,Gauge.lift,(g.linear _).2]

end Developed

end
end Oct.Lattice
