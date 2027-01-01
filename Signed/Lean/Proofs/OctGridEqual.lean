import OctGridPad

/-! Both assemblies may have exactly the prescribed number of blocks.
The separation between the Hausdorff distances is strict, so it survives
a sufficiently small finite padding on either drawing. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.GridProof
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch
variable {i j v w : Grid} {C U : Finset Grid}



open Metric

theorem cap_marks (hl : 0 < l) : (capBlock l hl).sites = (rect 0 0).image (capPoint l) := by
  have eq : (I 0 0).sites = Six.terminals := by
    have trivial : (I 0 0).place = id := by
      funext v
      apply Plane.ext
      simp [I,Switch.shift,Block.place,vector]
    rw [Block.sites,trivial,image_id]
  rw [Block.sites,← eq,I_sites,image_image]
  apply image_congr
  intro i _
  apply Plane.ext
  simp [capBlock,Block.place,Function.comp,Switch.pt,capPoint]

theorem unit_marks : capPoint 1 = Switch.pt := by
  funext i;apply Plane.ext;simp [capPoint,Switch.pt]

theorem Padding.site_error (h : Padding s t P Q D) (pos : 0 < D) :
    hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ D :=
  hausdorffDist_le_of_mem_dist pos.le (fun x hx => ⟨x,h.marks hx,by rw [dist_self];exact pos.le⟩) h.sites

theorem Padding.drawing_error (h : Padding s t P Q D) (pos : 0 < D) :
    hausdorffDist (ink P) (ink Q) ≤ D :=
  hausdorffDist_le_of_mem_dist pos.le (fun x hx => ⟨x,h.drawing hx,by rw [dist_self];exact pos.le⟩) h.image

theorem error_sum {X Y X' Y' : Set Plane} (hX : X.Nonempty) (hY : Y.Nonempty)
    (bX : Bornology.IsBounded X) (bY : Bornology.IsBounded Y)
    (hX' : X'.Nonempty) (hY' : Y'.Nonempty)
    (bX' : Bornology.IsBounded X') (bY' : Bornology.IsBounded Y')
    (dx : hausdorffDist X X' ≤ D) (dy : hausdorffDist Y Y' ≤ D) :
    hausdorffDist X Y ≤ hausdorffDist X' Y'+2*D := by
  have l := hausdorffEDist_ne_top_of_nonempty_of_bounded hX hX' bX bX'
  have r := hausdorffEDist_ne_top_of_nonempty_of_bounded hY' hY bY' bY
  have u := hausdorffDist_triangle (u:=Y) l
  have v := hausdorffDist_triangle' (s:=X') r
  rw [hausdorffDist_comm (s:=Y)] at dy
  linarith only [dx,dy,u,v]

theorem exact_area (n m : ℕ) (hn : 0<n) (slots : 288*(n+1) ≤ m) (hd : 0<D) :
    ∃ (s t : Finset Plane) (A B : Assembly.Matrix) (P Q : List Block),
      Layout s A P ∧ Layout t B Q ∧ P.length = m ∧ Q.length = m ∧
      hausdorffDist (ink P) (ink Q) ≤ 30+2*D ∧
      (n:ℝ)/4-22-2*D ≤ hausdorffDist (↑s : Set Plane) (↑t : Set Plane) := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  let a := capBlock n pos
  have p := Layout.one a
  have h := (compact p).2.1
  rw [ink_one] at h
  obtain ⟨L,cap,cover⟩ := part_boxes a hn le_rfl
  obtain ⟨C,S,Q,net,limit,active,reach⟩ := select_area h cover
  obtain ⟨⟨B,q⟩,unit⟩ := net.plan.packet
  have eq := net.size
  have capLayout : Layout ((rect 0 0).image (capPoint n)) a.threshold [a] := by
    rw [← cap_marks pos];exact p
  have sheet : Layout (S.image (capPoint 1)) B Q := by rw [unit_marks];exact q
  obtain ⟨s',A',P',p',sz,pad⟩ := pad_to pos hd capLayout (by simp [a,capBlock]) (show [a].length ≤ m by simp;omega)
  obtain ⟨t',B',Q',q',tz,add⟩ := pad_to one_pos hd sheet unit (show Q.length ≤ m by omega)
  rw [← cap_marks pos] at pad
  rw [unit_marks] at add
  refine ⟨_,_,_,_,_,_,p',q',sz,tz,?_,?_⟩
  · have dl := pad.drawing_error hd
    have dr := add.drawing_error hd
    rw [hausdorffDist_comm] at dl dr
    exact (error_sum (compact p').2.1.nonempty (compact q').2.1.nonempty
      (compact p').1.isBounded (compact q').1.isBounded (compact p).2.1.nonempty (compact q).2.1.nonempty
      (compact p).1.isBounded (compact q).1.isBounded dl dr).trans
      (add_le_add_left (network_gap net reach active) _)
  have hm := mark_gap net reach
  change (n:ℝ)/4-22 ≤ _ at hm
  have live {s A P} (h : Layout s A P) : (↑s : Set Plane).Nonempty :=
    Finset.coe_nonempty.mpr (card_pos.mp (by obtain ⟨_,c⟩ := h.size;omega))
  have d := error_sum (live p) (live q) a.sites.finite_toSet.isBounded
    (S.image Switch.pt).finite_toSet.isBounded (live p') (live q')
    s'.finite_toSet.isBounded t'.finite_toSet.isBounded (pad.site_error hd) (add.site_error hd)
  linarith only [hm,d]

end Oct.GridProof
#print axioms Oct.GridProof.exact_area
