import OctLatticeRim

/-!
Recover a lifted sector directly from a nonzero initial segment in a panel.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset
variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {i j k : V} {v : Label D} {w : ℝ × ℝ}

/-- Actual entry into a triangular panel by a positive fraction of the
leaf displacement. The panel and point live in the abstract polygon. -/
def Starts (D : Complex V) (p : V → Plane) (v : Label D) (w : ℝ × ℝ) :=
  ∃ (f : Face D) (x : Point D) (t : ℝ), v.val ∈ f.val ∧ x ∈ panel D f ∧
    0 < t ∧ (develop D p x).pt - (p v.val).pt = t • w

theorem ordered_panel (h : Regular D p) {f : Face D} (hi : i ∈ f.val) :
    ∃ j k, Left D p i j k ∧ f.val = {i,j,k} := by
  have hc : (f.val.erase i).card = 2 := by rw [card_erase_of_mem hi,h.size _ f.property]
  obtain ⟨j,k,_,he⟩ := card_eq_two.mp hc
  have hf : f.val = {i,j,k} := by rw [← he,insert_erase hi]
  have g : ({j,k,i} : Finset V) ∈ D := by rw [tri_rotate,← hf]; exact f.property
  rcases h.choose_order g with u|u
  · exact ⟨j,k,u.rotate.rotate,hf⟩
  · exact ⟨k,j,u.rotate.rotate,by rw [hf,Finset.pair_comm j k]⟩

theorem point_in_angle {x : Point D} {f : Face D}
    (hx : x ∈ panel D f) (hf : f.val = {i,j,k}) (hc : f.val.card = 3) :
    (develop D p x).pt - (p i).pt =
      x.val j • ((p j).pt-(p i).pt) + x.val k • ((p k).pt-(p i).pt) := by
  obtain ⟨hij,hik,hjk⟩ := three_distinct hc hf
  change x.val ∈ simplex f.val at hx
  rw [develop,← evaluate_subset p (in_vertices f.property) hx]
  have he := hx.2.2
  simp [hf,hij,hik,hjk] at he
  apply Prod.ext <;> simp [evaluate,hf,hij,hik,hjk]
  · linear_combination (p i).pt.1 * he
  · linear_combination (p i).pt.2 * he

theorem Between.generated {a b : ℝ × ℝ} {s t : ℝ}
    (h : 0 < det a b) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Between a (s • a + t • b) b := by
  have hl : det a (s • a + t • b) = t * det a b := by simp [det]; ring
  have hr : det (s • a + t • b) b = s * det a b := by simp [det]; ring
  exact ⟨by rw [hl]; exact mul_nonneg ht h.le,by rw [hr]; exact mul_nonneg hs h.le⟩

theorem reflect_add (ε : Bool) (a b : ℝ × ℝ) :
    reflect ε (a+b) = reflect ε a + reflect ε b := by cases ε <;> simp [reflect,mirror,add_comm]

theorem Starts.in_face (h : Starts D p v w) {ε : Bool} (reg : Regular D (aligned ε p)) :
    ∃ j k, Left D (aligned ε p) v.val j k ∧
      Between (reflect ε ((p j).pt-(p v.val).pt))
        (reflect ε w) (reflect ε ((p k).pt-(p v.val).pt)) := by
  obtain ⟨f,x,t,hi,hx,ht,he⟩ := h
  obtain ⟨j,k,hg,hf⟩ := ordered_panel reg hi
  refine ⟨j,k,hg,?_⟩
  have e := congrArg (reflect ε) (he.symm.trans (point_in_angle hx hf (reg.size _ f.property)))
  rw [reflect_smul,reflect_add,reflect_smul,reflect_smul] at e
  apply Between.unscale (l:=t) _ ht
  rw [e,reflect_sub,reflect_sub]
  exact Between.generated hg.2 (hx.1 j) (hx.1 k)

namespace Developed
variable (U : Developed D p)

theorem occupied {i : ℕ} (hi : ValidKey (count D) i)
    (h : Starts D p (U.rim.key i) w) :
    ∃ (l : List ℕ) (a b : ℕ) (r : List ℕ),
      U.rim.star i = l ++ a::b::r ∧
      Between (U.rim.point a-U.rim.point i) (reflect U.chart.reversed w)
        (U.rim.point b-U.rim.point i) := by
  obtain ⟨j,k,hg,hb⟩ := h.in_face U.reg
  have e := ((U.fans.star i hi).face j k).mpr hg
  obtain ⟨l,r,he⟩ := e.map U.listing.index
  refine ⟨_,_,_,_,he,?_⟩
  unfold Rim.point
  rw [U.chart.difference,U.chart.difference]
  have hj : (U.rim.key (U.listing.index j)).val = j := U.fans.key_at e.first
  have hk : (U.rim.key (U.listing.index k)).val = k := U.fans.key_at e.second
  rw [hj,hk]
  rw [reflect_sub,reflect_sub] at hb
  exact hb

variable {J X H : Type*} [Fintype H] [DecidableEq H] [DecidableEq X]
    {m : Label D → X} {A : Pressure.Arms X H} {x : X → ℝ × ℝ}
    (P : Pressure.Pure A m x J)

theorem entrance (h : ∀ j, Starts D p j (leafVector P j)) :
    Nonempty (U.rim.Entrance P) := by
  have all (i : ℕ) : ∃ (l : List ℕ) (a b : ℕ) (r : List ℕ),
      1 ≤ i → i ≤ U.rim.m → U.rim.star i = l ++ a::b::r ∧
        Between (U.rim.point a-U.rim.point i)
          (reflect U.chart.reversed (leafVector P (U.rim.key i))) (U.rim.point b-U.rim.point i) := by
    by_cases hi : ValidKey (count D) i
    · obtain ⟨l,a,b,r,he⟩ := U.occupied hi (h _)
      exact ⟨l,a,b,r,fun _ _ => he⟩
    · exact ⟨[],0,0,[],fun lo up => (hi ⟨lo,up⟩).elim⟩
  choose l a b r he using all
  exact ⟨⟨l,a,b,r,fun i lo up => (he i lo up).1,fun i lo up => (he i lo up).2⟩⟩

end Developed

end
end Oct.Lattice
