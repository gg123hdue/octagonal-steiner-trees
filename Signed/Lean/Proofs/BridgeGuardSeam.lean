import BridgeGuardChart
/-! Affine first pieces and transported opening angles in an arbitrary positive physical mesh. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace Oct.Bridge.Rooted.Guarded
open Oct.Lattice Oct.Marked Oct.Motion
open Oct.Lattice.Wind hiding count
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {A : Motion.Mesh V} {p : V → XY}

variable {d : A.Cycle} {f g : Face A.faces} {x y z : A.Pt} {i j k : V}

theorem map_pair (G : Fits A p d) (t : A.Triangle f i j k) (hx : x ∈ panel A.faces f) :
    G.lift f.val (A.coords p x - p i) = output d x - target d i := by
  have s := point_in_angle (p:=Motion.Mesh.placement p) hx t.eq (A.polygon.card _ f.property)
  have u := point_in_angle (p:=Motion.Mesh.placement (target d)) hx t.eq (A.polygon.card _ f.property)
  change A.coords p x - p i = x.val j • (p j - p i) + x.val k • (p k - p i) at s
  change output d x - target d i =
    x.val j • (target d j - target d i) + x.val k • (target d k - target d i) at u
  have hi : i ∈ f.val := by simp [t.eq]
  have hj : j ∈ f.val := by simp [t.eq]
  have hk : k ∈ f.val := by simp [t.eq]
  rw [s,u,Wind.Gauge.lift,(G.linear _).1,(G.linear _).2,(G.linear _).2,
    G.fit _ f.property i hi j hj,G.fit _ f.property i hi k hk]

theorem map_diff (G : Fits A p d) (hx : x ∈ panel A.faces f) (hy : y ∈ panel A.faces f) :
    G.lift f.val (A.coords p y - A.coords p x) = output d y - output d x := by
  obtain ⟨i,j,k,t⟩ := A.any_triangle f
  rw [← sub_sub_sub_cancel_right (A.coords p y) (A.coords p x) (p i),
      ← sub_sub_sub_cancel_right (output d y) (output d x) (target d i)]
  rw [sub_eq_add_neg,Wind.Gauge.lift,(G.linear _).1,Wind.Map.neg,
      ← map_pair G t hy,← map_pair G t hx,sub_eq_add_neg]
  rfl

omit [Fintype V] in
theorem at_seam (hp : Positive A.faces (Motion.Mesh.placement p))
    (h : y ∈ panel A.faces f) (g' : y ∈ panel A.faces g) (free : Developed.FreePoint y)
    (ne : f ≠ g) :
    ∃ i j k l, A.Triangle f i j k ∧ A.Triangle g j i l ∧
      0 < area (p i) (p j) (p k) ∧ 0 < area (p j) (p i) (p l) := by
  obtain ⟨i,j,d,t,u⟩ := Developed.two_vertices free
  obtain ⟨k,hk⟩ := A.complete_triangle d (Developed.at_face h t) (Developed.at_face h u)
  obtain ⟨l,hl⟩ := A.complete_triangle d (Developed.at_face g' t) (Developed.at_face g' u)
  have s := A.area_sign p hp ne hk hl
  rcases mul_neg_iff.mp s with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨i,j,k,l,hk,⟨by rw [insert_comm];exact hl.eq,d.symm,hl.jk,hl.ik⟩,a,
      by rw [area_swap];exact neg_pos.mpr b⟩
  exact ⟨j,i,k,l,⟨by rw [insert_comm];exact hk.eq,d.symm,hk.jk,hk.ik⟩,hl,
    by rw [area_swap];exact neg_pos.mpr a,b⟩

omit [Fintype V] in
theorem side_height (h : x ∈ panel A.faces f) (u : A.Triangle f i j k)
    (s : 0 < area (p i) (p j) (p k)) : 0 ≤ area (p i) (p j) (A.coords p x) := by
  rw [A.tri_area p u h]
  exact mul_nonneg (h.1 _) s.le

omit [Fintype V] in
theorem seam_turn {a b : Face A.faces} (hp : Positive A.faces (Motion.Mesh.placement p))
    (a1 : x ∈ panel A.faces a) (a2 : y ∈ panel A.faces a)
    (b1 : y ∈ panel A.faces b) (b2 : z ∈ panel A.faces b) (free : Developed.FreePoint y)
    {u v : Vec} {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (f : A.coords p y-A.coords p x = l • u) (g : A.coords p z-A.coords p y = m • v)
    (h : OpenTurn u v) :
    Wind.Step A.faces p a.val u b.val v := by
  obtain ⟨t,hu,hv⟩ := h
  have nx := (nonzero hu).2
  have ny := (nonzero hv).2
  by_cases e : a = b
  · subst b; exact .face nx ny
  obtain ⟨i,j,k,r,ea,eb,pa,pb⟩ := at_seam hp a2 b1 free e
  have lft := side_height a1 ea pa
  have mid := side_height a2 ea pa
  have ctr := side_height b1 eb pb
  have rgt := side_height b2 eb pb
  have tu : 0 ≤ Lattice.det (p i-p j) u := by
    apply nonneg_of_mul_nonneg_right _ hl
    rw [show l * Lattice.det (p i-p j) u =
        Lattice.det (p i-p j) (l • u) by simp [Lattice.det]; ring,← f]
    simp only [area,Lattice.det,Prod.fst_sub,Prod.snd_sub] at lft ctr ⊢
    linarith only [lft,ctr]
  have tv : 0 ≤ Lattice.det (p i-p j) v := by
    apply nonneg_of_mul_nonneg_right _ hm
    rw [show m * Lattice.det (p i-p j) v =
        Lattice.det (p i-p j) (m • v) by simp [Lattice.det]; ring,← g]
    simp only [area,Lattice.det,Prod.fst_sub,Prod.snd_sub] at mid rgt ⊢
    linarith only [mid,rgt]
  have axis : p i-p j ≠ 0 := (nonzero
    (show 0 < Lattice.det (p i-p j) (p r-p j) from pb)).1
  have ai : i ∈ a.val := by rw [ea.eq];simp
  have aj : j ∈ a.val := by rw [ea.eq];simp
  have bi : i ∈ b.val := by rw [eb.eq];simp
  have bj : j ∈ b.val := by rw [eb.eq];simp
  by_cases alt : Lattice.det (p i-p j) u = 0 ∨ Lattice.det (p i-p j) v = 0
  · exact .along a.property b.property aj ai bj bi axis nx ny alt
  exact .seam a.property b.property aj ai bj bi
    (lt_of_le_of_ne tu (fun t => alt (.inl t.symm))) (lt_of_le_of_ne tv (fun t => alt (.inr t.symm)))

end Oct.Bridge.Rooted.Guarded
