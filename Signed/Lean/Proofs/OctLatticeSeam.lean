import OctLatticeProjection

/-!
Two consecutive physical pieces across an interior point induce an admissible change of frame.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset
open Wind hiding count
namespace Developed
variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}
    (U : Developed D p) {x y z : Point D} {a b : Face D} {i j k : V}

def FreePoint (x : Point D) := ∀ i : Label D, x ≠ asPoint D i

theorem two_vertices (free : FreePoint x) :
    ∃ i j, i ≠ j ∧ 0 < x.val i ∧ 0 < x.val j := by
  have sp := simplex_point x
  have pos : ∃ i ∈ vertices D, 0 < x.val i := by
    by_contra! hn
    have e := sum_nonpos hn
    linarith [sp.2.2]
  obtain ⟨i,hi,hp⟩ := pos
  by_contra! bad
  have vanish (k : V) (u : k ≠ i) : x.val k = 0 := le_antisymm
    (bad i k u.symm hp) (sp.1 k)
  have eq := sp.2.2
  rw [sum_eq_single_of_mem i hi (fun j _ ne => vanish j ne)] at eq
  apply free ⟨i,hi⟩
  apply Subtype.ext
  funext j
  change x.val j = dirac i j
  by_cases h : j = i
  · subst j; simp [dirac,eq]
  simp [dirac,h,vanish j h]

theorem at_face (h : x ∈ panel D a) (p : 0 < x.val i) : i ∈ a.val := by
  by_contra n
  exact p.ne' (h.2.1 i n)

include U in
theorem pair_third (hi : i ∈ a.val) (hj : j ∈ a.val) (ne : i ≠ j) :
    ∃ k, a.val = {i,j,k} := by
  have size := U.reg.size _ a.property
  have two : (a.val.erase i).card = 2 := by rw [card_erase_of_mem hi,size]
  have hj' := mem_erase.mpr ⟨ne.symm,hj⟩
  have one : ((a.val.erase i).erase j).card = 1 := by rw [card_erase_of_mem hj',two]
  obtain ⟨k,e⟩ := card_eq_one.mp one
  exact ⟨k,by rw [← e,insert_erase hj',insert_erase hi]⟩

theorem together (h : x ∈ panel D a) (g : x ∈ panel D b) (free : FreePoint x)
    (ne : a ≠ b) :
    ∃ i j k l, a.val = {i,j,k} ∧ b.val = {j,i,l} ∧
      Left D (aligned U.chart.reversed p) i j k ∧
      Left D (aligned U.chart.reversed p) j i l := by
  obtain ⟨i,j,d,t,u⟩ := two_vertices free
  obtain ⟨k,hk⟩ := U.pair_third (at_face h t) (at_face h u) d
  obtain ⟨l,hl⟩ := U.pair_third (at_face g t) (at_face g u) d
  have m : ({i,j,k} : Finset V) ∈ D := by rw [← hk];exact a.property
  have n : ({i,j,l} : Finset V) ∈ D := by rw [← hl];exact b.property
  have kl : k ≠ l := fun e => ne (Subtype.ext (by rw [hk,hl,e]))
  rcases U.reg.choose_order m with s|s <;> rcases U.reg.choose_order n with r|r
  · exact (kl (U.reg.unique s r)).elim
  · exact ⟨i,j,k,l,hk,by rw [hl,insert_comm],s,r⟩
  · exact ⟨j,i,k,l,by rw [hk,insert_comm],hl,s,r⟩
  exact (kl (U.reg.unique s r)).elim

theorem side_height (hx : x ∈ panel D a) (eq : a.val = {i,j,k})
    (c : Left D (aligned U.chart.reversed p) i j k) :
    0 ≤ det (U.source j-U.source i) (U.dev x-U.source i) := by
  have e := point_in_angle (p:=aligned U.chart.reversed p) hx eq (U.reg.size _ a.property)
  change U.dev x-U.source i =
    x.val j • (U.source j-U.source i) + x.val k • (U.source k-U.source i) at e
  have d : 0 < det (U.source j-U.source i) (U.source k-U.source i) := c.2
  rw [e]
  convert mul_nonneg (hx.1 k) d.le using 1
  simp [det];ring

theorem seam_turn (a1 : x ∈ panel D a) (a2 : y ∈ panel D a)
    (b1 : y ∈ panel D b) (b2 : z ∈ panel D b) (free : FreePoint y)
    {u v : Vec} {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (f : U.dev y-U.dev x = l • u) (g : U.dev z-U.dev y = m • v)
    (h : OpenTurn u v) :
    Wind.Step D U.source a.val u b.val v := by
  obtain ⟨t,hu,hv⟩ := h
  have nx := (nonzero hu).2
  have ny := (nonzero hv).2
  by_cases e : a = b
  · subst b; exact .face nx ny
  obtain ⟨i,j,k,r,ea,eb,pa,pb⟩ := U.together a2 b1 free e
  have lft := U.side_height a1 ea pa
  have mid := U.side_height a2 ea pa
  have ctr := U.side_height b1 eb pb
  have rgt := U.side_height b2 eb pb
  have tu : 0 ≤ det (U.source i-U.source j) u := by
    apply nonneg_of_mul_nonneg_right _ hl
    rw [show l * det (U.source i-U.source j) u =
        det (U.source i-U.source j) (l • u) by simp [det]; ring,← f]
    simp only [det,Prod.fst_sub,Prod.snd_sub] at lft ctr ⊢
    linarith only [lft,ctr]
  have tv : 0 ≤ det (U.source i-U.source j) v := by
    apply nonneg_of_mul_nonneg_right _ hm
    rw [show m * det (U.source i-U.source j) v =
        det (U.source i-U.source j) (m • v) by simp [det]; ring,← g]
    simp only [det,Prod.fst_sub,Prod.snd_sub] at mid rgt ⊢
    linarith only [mid,rgt]
  have axis : U.source i-U.source j ≠ 0 := (nonzero
    (show 0 < det (U.source i-U.source j) (U.source r-U.source j) from pb.2)).1
  have ai : i ∈ a.val := by rw [ea];simp
  have aj : j ∈ a.val := by rw [ea];simp
  have bi : i ∈ b.val := by rw [eb];simp
  have bj : j ∈ b.val := by rw [eb];simp
  by_cases alt : det (U.source i-U.source j) u = 0 ∨ det (U.source i-U.source j) v = 0
  · exact .along a.property b.property aj ai bj bi axis nx ny alt
  exact .seam a.property b.property aj ai bj bi
    (lt_of_le_of_ne tu (fun t => alt (.inl t.symm))) (lt_of_le_of_ne tv (fun t => alt (.inr t.symm)))

end Developed

end
end Oct.Lattice
