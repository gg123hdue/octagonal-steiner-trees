import OctLatticeProject

/-!
The occurrence of the entering panel is fixed by the lifted arm itself.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Wind hiding count

namespace Developed
variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane} (U : Developed D p)

def StartsIn (p : V → Plane) (i : Label D) (w : Vec) (f : Face D) :=
  ∃ (x : Point D) (t : ℝ), i.val ∈ f.val ∧ x ∈ panel D f ∧
    0 < t ∧ (develop D p x).pt - (p i.val).pt = t • w

theorem start_index {i : ℕ} {f : Face D} {w : Vec} (hi : ValidKey (count D) i)
    (h : StartsIn p (U.rim.key i) w f) :
    ∃ (l : List ℕ) (a b : ℕ) (r : List ℕ),
      U.rim.star i = l ++ a::b::r ∧
      Between (U.rim.point a-U.rim.point i) (reflect U.chart.reversed w)
        (U.rim.point b-U.rim.point i) ∧ U.panelAt i a b = f.val := by
  obtain ⟨x,t,m,hx,ht,g⟩ := h
  obtain ⟨j,k,hg,hf⟩ := ordered_panel U.reg m
  have hb := congrArg (reflect U.chart.reversed)
    (g.symm.trans (point_in_angle hx hf (U.reg.size _ f.property)))
  rw [reflect_smul,reflect_add,reflect_smul,reflect_smul] at hb
  have e := ((U.fans.star i hi).face j k).mpr hg
  obtain ⟨l,r,he⟩ := e.map U.listing.index
  refine ⟨_,_,_,_,he,?_,?_⟩
  · have hj : (U.rim.key (U.listing.index j)).val = j := U.fans.key_at e.first
    have hk : (U.rim.key (U.listing.index k)).val = k := U.fans.key_at e.second
    apply Between.unscale (l:=t) _ ht
    unfold Rim.point
    rw [U.chart.difference,U.chart.difference,hj,hk,hb,reflect_sub,reflect_sub]
    exact Between.generated hg.2 (hx.1 j) (hx.1 k)
  rw [panelAt,U.fans.key_at e.first,U.fans.key_at e.second]
  exact hf.symm

variable {J X H : Type*} [Fintype H] [DecidableEq H] [DecidableEq X]
    {m : Label D → X} {A : Pressure.Arms X H} {x : X → ℝ × ℝ}
    (P : Pressure.Pure A m x J) (f : Label D → Face D) {b : ℝ}

theorem pick (h : ∀ j, StartsIn p j (leafVector P j) (f j)) :
    ∃ e : U.rim.Entrance P, ∀ i, 1 ≤ i → i ≤ U.rim.m →
      U.panelAt i (e.a i) (e.b i) = (f (U.rim.key i)).val := by
  have all (i : ℕ) : ∃ (l : List ℕ) (a b : ℕ) (r : List ℕ),
      1 ≤ i → i ≤ U.rim.m → U.rim.star i = l ++ a::b::r ∧
        Between (U.rim.point a-U.rim.point i)
          (reflect U.chart.reversed (leafVector P (U.rim.key i))) (U.rim.point b-U.rim.point i) ∧
        U.panelAt i a b = (f (U.rim.key i)).val := by
    by_cases hi : ValidKey (count D) i
    · obtain ⟨l,a,b,r,he⟩ := U.start_index hi (h _)
      exact ⟨l,a,b,r,fun _ _ => he⟩
    · exact ⟨[],0,0,[],fun lo up => (hi ⟨lo,up⟩).elim⟩
  choose l a b r he using all
  exact ⟨⟨l,a,b,r,fun i lo up => (he i lo up).1,fun i lo up => (he i lo up).2.1⟩,
    fun i lo up => (he i lo up).2.2⟩

def arrow (i : ℕ) : Ray V :=
  ⟨(f (U.rim.key i)).val,U.rim.rayAt P i⟩

structure Located (g : U.Lens) {t : ℝ} (G : Bridge.Geometry r t U.chart.run) : Prop where
  real : U.rim.Grounded P G
  sectors : ∀ i, 1 ≤ i → i ≤ G.M.m →
    let first := Bridge.nextAt G.M.m i
    let last := Bridge.prevAt G.M.m i
    (∀ {a : Finset V}, U.Holds i first a →
      g.Angle (U.axis i first a) (U.arrow P f i)
        ((G.front i:ℝ)+1-U.rim.part G i first)) ∧
    (∀ {a : Finset V}, U.Holds i last a →
      g.Angle (U.arrow P f i) (U.axis i last a)
        ((G.back i:ℝ)+U.rim.part G i last))

theorem locate [Fintype X] (g : U.Lens) (d : Polygon D) (unit : UnitMesh D p)
    (hr : 4 ≤ U.chart.run) (mark : ∀ i, placed D p i = x (m i))
    (entry : ∀ i, StartsIn p i (leafVector P i) (f i))
    (local_min : Pressure.Local A m x (labelDist D p) b)
    (hm : Function.Injective m) (hpos : 0 < b) (hb : b ≤ (7+r)/10)
    (cost : A.cost x = Pressure.aim (Label D) b) :
    ∃ (t : ℝ) (G : Bridge.Geometry r t U.chart.run),
      Bridge.Parameters r U.chart.s t U.chart.run ∧ U.Located P f g G := by
  obtain ⟨enter,hface⟩ := U.pick P f entry
  obtain ⟨t,_,G,pars,_,size,stars,middle,lab,_,heads,front⟩ :=
    U.rim.from_local P hr mark enter (U.complete d unit) local_min
      (fun _ _ hn => (unit.intrinsic d hn).1) hm (d.label_symm p) hpos hb cost
  refine ⟨t,G,pars,U.rim.ground P hr enter G size stars middle lab heads front,?_⟩
  intro i lo hi
  have hi' := hi.trans_eq size
  have hit := congrFun stars i |>.trans (enter.hit i lo hi')
  obtain ⟨l,hl,he⟩ := (U.rim.routes P enter).shape i lo hi'
  have ray : U.rim.rayAt P i = l • compass (G.dir i) := by
    rw [heads,compass_pure]
    exact he
  have hd : G.dir i < 8 := by rw [heads]; exact direction_lt _ _
  have occ := (U.rim.actual_sectors G hr stars lab i).occupy (G.shape i lo hi)
    hit (enter.cone i lo hi') hd hl ray
  have h := project_occupied g (enter.hit i lo hi') occ
  have e : U.arrow P f i = U.ArmAt i (enter.a i) (enter.b i) (U.rim.rayAt P i) := by
    rw [arrow,ArmAt,hface i lo hi']
  dsimp only [Bridge.Geometry.back,Bridge.Geometry.fan]
  rw [e,front,← size]
  exact h

end Developed

end
end Oct.Lattice
