import OctFillJointCap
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



namespace Bend

private theorem elastic {w v : V} (nw : N w=1) (_kpos : 0<k)
    (h : max l k ≤ N (v-l • w)) : k ≤ N (v-min l k • w) := by
  rcases le_total l k with lower|more
  · rw [min_eq_left lower];exact (le_max_right _ _).trans h
  rw [min_eq_right more]
  have aux := N_add_le (v-k • w) ((k-l) • w)
  rw [show v-k • w +(k-l) • w = v-l • w by rw [sub_smul];abel,N_smul,nw,
    abs_of_nonpos (sub_nonpos.mpr more)] at aux
  linarith only [aux,(le_max_left _ _).trans h]

theorem neighbour (p : Layout s A P) (ma : a∈P) (mb : b∈P) (ne : a≠b)
    (share : a.place p₀∈b.sites) (hf : Move F) (inv : Function.LeftInverse F a.orient)
    (mx : x∈b.sites) (edge : dist x (a.place p₀) = b.scale) :
    (F (x.pt-(a.place p₀).pt)).2 ≤ a.scale/8 := by
  let v := F (x.pt-(a.place p₀).pt)
  have norm : N v=b.scale := (hf.norm _).trans edge
  have test {i : Plane} (hi : i∈Model.six) (fee : dist p₀ i = 1) :
      b.scale ≤ N (v-min a.scale b.scale • (i.pt-p₀.pt)) := by
    have different : i≠p₀ := by intro e;rw [e,dist_self] at fee;norm_num at fee
    have out : x≠a.place p₀ := by intro e;rw [e,dist_self] at edge;exact b.pos.ne edge
    have price := p.incidence.cross_scale ma mb ne a.mark0 share (site a hi) mx
      (a.inj.ne different) out
    rw [dist_comm,Plane.dist_def,←sub_sub_sub_cancel_right x.pt (a.place i).pt (a.place p₀).pt,
      placed_diff,←hf.norm,hf.sub,hf.scalar,inv] at price
    apply elastic _ b.pos price
    simpa [Plane.dist_def] using (dist_comm i p₀).trans fee
  have lo := test (show p₁∈Model.six by simp [Model.six]) Model.d01
  have hi := test (show p₂∈Model.six by simp [Model.six]) Model.d02
  simp [p₀,p₁,p₂] at lo hi
  exact (height_bound _ norm b.pos (lt_min a.pos b.pos) lo hi (min_le_right ..)).trans
    (by linarith only [min_le_left a.scale b.scale])

end Bend
end Oct.Fill
#print axioms Oct.Fill.Bend.neighbour
