import MotionInverse
import MotionTransport

/-! Positivity transfers under a coordinate-preserving homeomorphism.
Local injectivity at an interior point of a shared side suffices for
the two entire panels, by simultaneous homothety. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Filter
open scoped Topology
namespace Oct.Motion.Mesh

variable {V : Type} [DecidableEq V] {T U : Mesh V}
  {p : V → XY} {f g : Face T.faces}

theorem common_pair (adj : Adjacent f.val g.val) :
    ∃ i j : V, i ≠ j ∧ i ∈ f.val ∧ j ∈ f.val ∧ i ∈ g.val ∧ j ∈ g.val := by
  rcases adj with same|⟨e,he,a,b⟩
  · obtain ⟨i,j,k,t⟩ := T.any_triangle f
    exact ⟨i,j,t.ij,by simp [t.eq],by simp [t.eq],by simp [←same,t.eq],by simp [←same,t.eq]⟩
  obtain ⟨i,j,h,rfl⟩ := Finset.card_eq_two.mp he
  exact ⟨i,j,h,a (by simp),a (by simp),b (by simp),b (by simp)⟩

theorem label_free (adj : Adjacent f.val g.val) :
    ∃ m ∈ panel T.faces f, m ∈ panel T.faces g ∧ ∀ i, m ≠ T.atLabel i := by
  obtain ⟨i,j,ne,a,b,c,d⟩ := common_pair (T:=T) adj
  obtain ⟨x,hx,v,_⟩ := T.blend (fun _ => 0) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show T.atLabel i ∈ panel T.faces f from dirac_mem a)
    (show T.atLabel j ∈ panel T.faces f from dirac_mem b)
  obtain ⟨y,hy,w,_⟩ := T.blend (fun _ => 0) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show T.atLabel i ∈ panel T.faces g from dirac_mem c)
    (show T.atLabel j ∈ panel T.faces g from dirac_mem d)
  have eq : y = x := Subtype.ext (w.trans v.symm)
  refine ⟨x,hx,eq ▸ hy,?_⟩
  intro k h
  rw [h] at v
  have u := congrFun v i
  by_cases e : i = k
  · subst k; norm_num [atLabel,asPoint,mix,dirac,ne] at u
  · norm_num [atLabel,asPoint,mix,dirac,ne,e] at u

theorem positive_of_charts
    (h : ∀ x : T.Pt, (∀ i, x ≠ T.atLabel i) →
      Fiber.Chart Set.univ (T.coords p) x) : Positive T.faces (placement p) := by
  intro f g adj x hx y hy same
  obtain ⟨m,mf,mg,free⟩ := label_free (T:=T) adj
  obtain ⟨A,ha,inj⟩ := h m free
  rw [nhds_subtype] at ha
  obtain ⟨B,hb,sub⟩ := Filter.mem_comap.mp ha
  have near (x : T.Pt) : ∀ᶠ t in 𝓝 (0:ℝ), mix t m.val x.val ∈ B := by
    have c : Continuous (fun t : ℝ => mix t m.val x.val) := by unfold mix; fun_prop
    exact (c.tendsto 0).eventually (by simpa [mix] using hb)
  have one : ∀ᶠ t in 𝓝 (0:ℝ), t < 1 := gt_mem_nhds zero_lt_one
  have gt : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hu,bx,by'⟩ := (gt.and
    ((one.and ((near x).and (near y))).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨u,_,uv,up⟩ := T.blend p ht.le hu.le mf hx
  obtain ⟨v,_,vv,vp⟩ := T.blend p ht.le hu.le mg hy
  have uA : u ∈ A := sub (show u.val ∈ B by rwa [uv])
  have vA : v ∈ A := sub (show v.val ∈ B by rwa [vv])
  have eq : T.coords p x = T.coords p y := congrArg Plane.pt same
  have same' := inj ⟨Set.mem_univ _,uA⟩ ⟨Set.mem_univ _,vA⟩ (by rw [up,vp,eq])
  have q := (uv.symm.trans (congrArg Subtype.val same')).trans vv
  exact Subtype.ext (smul_right_injective _ ht.ne' (add_left_cancel q))

variable [Fintype V] {n : ℕ} {hp : Positive T.faces (placement p)}
  {o : T.Cycle} (A : Atlas o n p hp U) {r : V}
  (fill : Fills (o.survey r n p hp).arcs 0 (Fintype.card V-1))

namespace Atlas

include A fill in
theorem positive : Positive U.faces (placement p) := by
  apply positive_of_charts (T:=U)
  let F := A.homeo fill
  intro y free
  have h (i : V) : F.symm y ≠ T.atLabel i := by
    intro e
    apply free i
    exact (F.apply_symm_apply y).symm.trans ((congrArg F e).trans (A.forward_label fill i))
  obtain ⟨B,hb,inj⟩ := T.fiber_chart p hp Set.univ h
  refine ⟨F.symm ⁻¹' B,F.symm.continuous.continuousAt.preimage_mem_nhds hb,?_⟩
  intro u hu v hv eq
  apply F.symm.injective
  exact inj ⟨Set.mem_univ _,hu.2⟩ ⟨Set.mem_univ _,hv.2⟩
    ((A.inverse_coords fill u).trans (eq.trans (A.inverse_coords fill v).symm))

end Atlas
end Oct.Motion.Mesh
