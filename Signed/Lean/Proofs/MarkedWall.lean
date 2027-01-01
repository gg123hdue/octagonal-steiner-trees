import MotionLocal
import MotionBary
import MarkedProjection
import MarkedValidity
import OctJunction

/-!
An exposed side of the abstract mesh has a single adjacent face.
Its affine supporting functional is valid locally at every nonlabel
point of that side, including the precise equality locus.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Pressure Finset Filter
open scoped Topology
variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY} {i j : V}

structure Wall (T : Mesh V) (p : V → XY) (i j : V) (u : XY) : Prop where
  ne : u ≠ 0
  full : ∀ x : T.Pt, x.val ∈ simplex {i,j} → dot u (T.coords p x) = dot u (p i)
  near : ∀ m : T.Pt, m.val ∈ simplex {i,j} → (∀ k, m ≠ T.atLabel k) →
    ∀ᶠ x in 𝓝 m, dot u (T.coords p x) ≤ dot u (p i) ∧
      (dot u (T.coords p x) = dot u (p i) → x.val ∈ simplex {i,j})

theorem side_wall (hp : Positive T.faces (Mesh.placement p))
    (ne : i≠j) (side : Number.Side T.faces i j) : ∃ u, Wall T p i j u := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨a,h,ia,ja,unique⟩ := side
  let f : Face T.faces := ⟨a,h⟩
  obtain ⟨k,t⟩ := T.complete_triangle (f:=f) ne ia ja
  let A := area (p i) (p j) (p k)
  have nz : A ≠ 0 := by
    intro eq
    exact hp.not_flat T.polygon _ h ⟨i,j,k,t.eq,eq⟩
  let u : XY := (A*((p j).2-(p i).2),A*((p i).1-(p j).1))
  have idn (z : XY) : dot u z - dot u (p i) = -A * area (p i) (p j) z := by
    simp [u,dot,area,Lattice.det]
    ring
  have sep : u≠0 := by
    intro zero
    have q := idn (p k)
    rw [zero] at q
    have lhs : dot 0 (p k) - dot 0 (p i) = 0 := by simp [dot]
    exact (mul_ne_zero (neg_ne_zero.mpr nz) nz) (q.symm.trans lhs)
  have val (x : T.Pt) (hx : x ∈ panel T.faces f) :
      dot u (T.coords p x) - dot u (p i) = -x.val k * A^2 := by
    rw [idn,T.tri_area p t hx]
    unfold A
    ring
  have inc : ({i,j} : Finset V) ⊆ f.val :=
    insert_subset ia (singleton_subset_iff.mpr ja)
  refine ⟨u,sep,?_,?_⟩
  · intro x hx
    have e := val x (simplex_subset inc hx)
    rw [hx.2.1 _ (by simp [t.ik.symm,t.jk.symm]),neg_zero,zero_mul] at e
    exact sub_eq_zero.mp e
  · intro m hm out
    have sup : T.supported m i j := fun k h l => hm.2.1 _ (by simp [h,l])
    obtain ⟨mi,mj⟩ := Mesh.nonzero_ends sup (out i) (out j)
    filter_upwards [T.star_near m] with x hx
    obtain ⟨g,hg⟩ := panel_cover x
    have same : g=f := Subtype.ext (unique _ g.property (T.pos_mem hg (hx _ mi))
      (T.pos_mem hg (hx _ mj)))
    subst g
    have e := val x hg
    refine ⟨sub_nonpos.mp (e.trans_le (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (hg.1 _)) (sq_nonneg _))),?_⟩
    intro eq
    have z : x.val k = 0 := by
      rw [eq,sub_self,eq_comm] at e
      exact neg_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (pow_ne_zero _ nz))
    refine simplex_restrict hg inc ?_
    intro l hl no
    have lk : l=k := by
      simp only [t.eq,mem_insert,mem_singleton] at hl no
      grind
    exact lk.symm ▸ z

end Oct.Marked
