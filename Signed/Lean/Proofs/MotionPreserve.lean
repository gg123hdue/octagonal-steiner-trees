import MotionRetile

/-! Geometric interior, arbitrary straight edges, and the full Steiner
infimum are preserved by a positive retriangulation. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Filter
open scoped Topology
namespace Oct.Motion.Mesh
variable {V : Type} [DecidableEq V] [Fintype V] {T U : Mesh V} {p : V → XY}

theorem interior_of_open {x : T.Pt} (hp : Positive T.faces (placement p))
    (free : ∀ i, x ≠ T.atLabel i)
    (op : Fiber.OpenAt Set.univ (T.coords p) x) :
    T.Interior x := by
  refine ⟨free,?_⟩
  rintro i j ne ⟨f,hf,fi,fj,uniq⟩ hx
  let a : Face T.faces := ⟨f,hf⟩
  have u : T.supported x i j := fun k ki kj => hx.2.1 k (by simp [ki,kj])
  have mem : x ∈ panel T.faces a := supported_panel u fi fj
  obtain ⟨pi,pj⟩ := nonzero_ends u (free i) (free j)
  obtain ⟨k,hk⟩ := T.complete_triangle (f:=a) ne fi fj
  have nz := T.area_ne p hp hk
  have zero : area (p i) (p j) (T.coords p x) = 0 := by
    rw [T.tri_area p hk mem,u k hk.ik.symm hk.jk.symm,zero_mul]
  let w := fun t : ℝ => mix t (T.coords p x) (p k)
  have c : Continuous w := by unfold w mix;fun_prop
  have near := op _ (T.star_near x)
  rw [← show w 0 = T.coords p x by simp [w,mix]] at near
  have ev : ∀ᶠ t in 𝓝[<] (0:ℝ), w t ∈
      T.coords p '' (Set.univ ∩ {y | T.Star x y}) :=
    (c.continuousWithinAt (x:=0) (s:=Set.Iio 0)).eventually near
  obtain ⟨t,⟨y,⟨_,star⟩,eq⟩,ht⟩ := (ev.and self_mem_nhdsWithin).exists
  obtain ⟨g,hy⟩ := panel_cover y
  have same : g = a :=
    Subtype.ext (uniq g.val g.property (T.pos_mem hy (star i pi)) (T.pos_mem hy (star j pj)))
  have ha : y ∈ panel T.faces a := same ▸ hy
  have he := T.tri_area p hk ha
  rw [eq,show w t = mix t (T.coords p x) (p k) from rfl,area_mix_right,zero,mul_zero,zero_add] at he
  have neg : t < 0 := ht
  exact neg.not_ge ((nn y k).trans_eq (mul_right_cancel₀ nz he).symm)

namespace Retile
variable (F : T.Retile U p) (hp : Positive T.faces (placement p))
    (hu : Positive U.faces (placement p)) {x y : T.Pt}

include hp hu in
theorem interior (h : T.Interior x) : U.Interior (F.homeo x) := by
  have free (i : V) : F.homeo x ≠ U.atLabel i :=
    fun e => h.1 _ (F.homeo.injective (e.trans (F.label i).symm))
  refine interior_of_open hu free ?_
  intro W hw
  have op := T.fiber_open p hp h (Filter.univ_mem)
    (F.homeo ⁻¹' W) (F.homeo.continuous.continuousAt hw)
  rw [F.coords]
  filter_upwards [op] with z hz
  obtain ⟨y,⟨_,hy⟩,ey⟩ := hz
  exact ⟨F.homeo y,⟨Set.mem_univ _,hy⟩,(F.coords y).trans ey⟩

include hp hu in
theorem straight {u : ℝ → T.Pt} (h : T.StraightEdge p x y u) :
    U.StraightEdge p (F.homeo x) (F.homeo y) (F.homeo ∘ u) :=
  ⟨congrArg F.homeo h.start,congrArg F.homeo h.finish,
    F.homeo.continuous.comp_continuousOn h.cont,
    fun t ht => by simp only [Function.comp_apply,F.coords,h.line _ ht],
    fun t ht => F.interior hp hu (h.clear t ht)⟩

include F in
theorem network_le (s : Finset V) :
    steiner (U.oct p) (s.map ⟨U.atLabel,U.at_inj⟩) ≤
      steiner (T.oct p) (s.map ⟨T.atLabel,T.at_inj⟩) := by
  obtain ⟨K,h,e,_⟩ := network_min (T.polygon.travel (placement p))
    (T.polygon.continuous _) (s.map ⟨T.atLabel,T.at_inj⟩)
  have g : Network (s.map ⟨U.atLabel,U.at_inj⟩) (push F.homeo K) := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    change Linked _ (U.atLabel i) (U.atLabel j)
    rw [← F.label,← F.label]
    exact (h _ (Finset.mem_map.mpr ⟨_,hi,rfl⟩) _ (Finset.mem_map.mpr ⟨_,hj,rfl⟩)).push F.homeo
  exact (steiner_le (U.polygon.travel _) g).trans
    ((weight_mono F.homeo K (fun a _ => (F.oct _ _).le)).trans_eq e)

include F in
theorem network_eq (s : Finset V) :
    steiner (U.oct p) (s.map ⟨U.atLabel,U.at_inj⟩) =
      steiner (T.oct p) (s.map ⟨T.atLabel,T.at_inj⟩) :=
  le_antisymm (F.network_le s) (F.inverse.network_le s)

end Retile
end Oct.Motion.Mesh
