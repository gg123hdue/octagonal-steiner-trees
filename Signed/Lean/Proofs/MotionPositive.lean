import MotionBarycentric

/-! Openness of positive developments, proved on the actual triangles
of the ear-grown disk. The determinant criterion also provides the two
complementary half-charts needed to lift motions across a seam. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Filter
open scoped Topology
namespace Oct.Motion

theorem near_half (v : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (1-t)*(1/2)+t*v ∈ Set.Icc (0:ℝ) 1 := by
  have cont : Continuous (fun t : ℝ => (1-t)*(1/2)+t*v) := by fun_prop
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, (1-t)*(1/2)+t*v ∈ Set.Icc (0:ℝ) 1 :=
    (cont.continuousAt.eventually (Icc_mem_nhds (by norm_num) (by norm_num)) :
      ∀ᶠ t in 𝓝 (0:ℝ), _).filter_mono nhdsWithin_le_nhds
  have h' : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (gt_mem_nhds zero_lt_one : ∀ᶠ t in 𝓝 (0:ℝ), t < 1).filter_mono nhdsWithin_le_nhds
  have h'' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hu,hv⟩ := (h''.and (h'.and h)).exists
  exact ⟨t,ht,hu.le,hv⟩

namespace Mesh

variable {V : Type} [DecidableEq V] (T : Mesh V)
  (p : V → XY) {i j k l : V} {f g : Face T.faces}

theorem complete_triangle (hij : i ≠ j) (hi : i ∈ f.val) (hj : j ∈ f.val) :
    ∃ k, T.Triangle f i j k := by
  have proper : ¬f.val ⊆ ({i,j} : Finset V) := by
    intro h
    have he := Finset.card_le_card h
    rw [T.polygon.card _ f.property] at he
    simp [hij] at he
  obtain ⟨k,hk,ne⟩ := Finset.not_subset.mp proper
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ne
  refine ⟨k,?_,hij,Ne.symm ne.1,Ne.symm ne.2⟩
  exact (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hi (Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hk)))
    (by simp [T.polygon.card _ f.property,hij,Ne.symm ne.1,Ne.symm ne.2])).symm

theorem any_triangle (f : Face T.faces) : ∃ i j k, T.Triangle f i j k := by
  obtain ⟨i,j,k,a,b,c,e⟩ := Finset.card_eq_three.mp (T.polygon.card _ f.property)
  exact ⟨i,j,k,e,a,b,c⟩

theorem edge_ne (hp : Positive T.faces (placement p)) (hij : i ≠ j)
    (hi : i ∈ f.val) (hj : j ∈ f.val) : p i ≠ p j := by
  intro e
  apply hij
  apply T.at_inj
  refine hp _ _ (Or.inl rfl) _ (show T.atLabel i ∈ panel T.faces f from dirac_mem hi)
    _ (show T.atLabel j ∈ panel T.faces f from dirac_mem hj) (Plane.ext ?_)
  exact (T.at_coords p i).trans (e.trans (T.at_coords p j).symm)

/-- A point of a face whose perpendicular foot lies in the common side
and whose third coefficient is strictly positive. -/
theorem inside_tip (h : T.Triangle f i j k) (q : Axis (p i) (p j)) :
    ∃ x ∈ panel T.faces f, 0 < x.val k ∧ q.along (T.coords p x) ∈ Set.Icc (0:ℝ) 1 := by
  have a : i ∈ f.val := by simp [h.eq]
  have b : j ∈ f.val := by simp [h.eq]
  have c : k ∈ f.val := by simp [h.eq]
  obtain ⟨t,ht,hu,hv⟩ := near_half (q.along (p k))
  obtain ⟨m,hm,_,e⟩ := T.blend p (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show T.atLabel i ∈ panel T.faces f from dirac_mem a)
    (show T.atLabel j ∈ panel T.faces f from dirac_mem b)
  obtain ⟨x,hx,v,w⟩ := T.blend p ht.le hu hm
    (show T.atLabel k ∈ panel T.faces f from dirac_mem c)
  refine ⟨x,hx,?_,?_⟩
  · rw [v]
    change 0 < (1-t)*m.val k + t*dirac k k
    rw [show dirac k k = 1 by simp [dirac],mul_one]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) (hm.1 k)) ht
  · rw [w,e,T.at_coords,T.at_coords,T.at_coords,q.mix_along,q.foot_along]
    exact hv

theorem area_ne (hp : Positive T.faces (placement p)) (h : T.Triangle f i j k) :
    area (p i) (p j) (p k) ≠ 0 := by
  have a : i ∈ f.val := by simp [h.eq]
  have b : j ∈ f.val := by simp [h.eq]
  let q := Axis.construct (T.edge_ne p hp h.ij a b)
  obtain ⟨x,hx,kx,ax⟩ := T.inside_tip p h q
  obtain ⟨y,hy,v,e⟩ := T.blend p ax.1 ax.2
    (show T.atLabel i ∈ panel T.faces f from dirac_mem a)
    (show T.atLabel j ∈ panel T.faces f from dirac_mem b)
  rw [T.at_coords,T.at_coords] at e
  intro he
  have same : x = y := by
    refine hp _ _ (Or.inl rfl) _ hx _ hy (Plane.ext ?_)
    change T.coords p x = T.coords p y
    rw [e]
    apply q.ext
    · rw [q.foot_along]
    · rw [q.foot_height]
      change area (p i) (p j) (T.coords p x) = 0
      rw [T.tri_area p h hx,he,mul_zero]
  rw [same,v] at kx
  simp [mix,atLabel,asPoint,dirac,h.ik.symm,h.jk.symm] at kx

theorem area_sign (hp : Positive T.faces (placement p)) (hfg : f ≠ g)
    (a : T.Triangle f i j k) (b : T.Triangle g i j l) :
    area (p i) (p j) (p k) * area (p i) (p j) (p l) < 0 := by
  have ia : i ∈ f.val := by simp [a.eq]
  have ja : j ∈ f.val := by simp [a.eq]
  have ib : i ∈ g.val := by simp [b.eq]
  have jb : j ∈ g.val := by simp [b.eq]
  let q := Axis.construct (T.edge_ne p hp a.ij ia ja)
  obtain ⟨x,hx,kx,ax⟩ := T.inside_tip p a q
  obtain ⟨y,hy,ly,ay⟩ := T.inside_tip p b q
  have sign := T.opposite p hp hfg a.ij ia ja ib jb hx hy q ax ay
  change area (p i) (p j) (T.coords p x) * area (p i) (p j) (T.coords p y) ≤ 0 at sign
  rw [T.tri_area p a hx,T.tri_area p b hy,mul_mul_mul_comm] at sign
  exact lt_of_le_of_ne (nonpos_of_mul_nonpos_right sign (mul_pos kx ly))
    (mul_ne_zero (T.area_ne p hp a) (T.area_ne p hp b))

end Mesh
end Oct.Motion
