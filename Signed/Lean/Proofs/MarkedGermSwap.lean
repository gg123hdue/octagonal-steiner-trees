import OctLatticeGermTransit
import MarkedBendTest

/-!
Two chordal patches in the same context. Forward and reverse maps need
not be inverses on the space of barycentric representatives. They are
inverses in the intrinsic pseudometric quotient.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Lattice.Germ
open Finset Oct.Marked
open Oct.Motion (XY)
open Oct.Extremal (dev)
variable {V : Type} [DecidableEq V] {P Q R : Complex V} {p : V → XY}
  {f : Point (R ∪ P) → Point (R ∪ Q)} {k : Point (R ∪ Q) → Point (R ∪ P)}

theorem transit_cycle (g : solid (R ∪ P) p) (hf : Replacement R P Q (dev p) f)
    (hk : Replacement R Q P (dev p) k) (old : chordal P (dev p) (Rounded.ofPlane 0))
    (x : Point (R ∪ P)) : gauge (R ∪ P) p x (k (f x)) = 0 := by
  rcases realize_union.mp x.property with out|inside
  · have e := hf.fixed x (realize_union.mpr (.inl out))
    have b : k (f x) = x := Subtype.ext ((hk.fixed _ (e.symm ▸ x.property)).trans e)
    rw [b,g.test.refl]
  obtain ⟨_,t⟩ := old.inside subset_union_right (x:=x) (y:=k (f x)) inside
    (hk.patch _ (hf.patch _ inside))
  rw [hk.dev,hf.dev,dist_self] at t
  exact le_antisymm t.bound (g.test.nn _ _)

theorem transit_swap (s : Swap R P Q (dev p)) (g : solid (R ∪ P) p) (h : solid (R ∪ Q) p)
    (old : chordal P (dev p) (Rounded.ofPlane 0)) (next : chordal Q (dev p) (Rounded.ofPlane 0))
    (a : chordal P (dev p) id) (b : chordal Q (dev p) id) :
    Nonempty (Transit (R ∪ P) p (R ∪ Q) p) := by
  obtain ⟨f,hf⟩ := s.toQ.replace s.cover.subset
  obtain ⟨k,hk⟩ := s.toP.replace s.cover.symm.subset
  let e := s.vertices_eq
  refine ⟨⟨g,h,rename e,f,hf.label e,fun _ => congrArg Plane.pt (hf.dev _),?_,?_,
    fun x => ⟨rename e.symm x,rfl⟩,?_⟩⟩
  · intro x y
    refine le_antisymm (hf.short next ((g x y).changeDev _)).2 ?_
    apply le_trans _ (hk.short old ((h (f x) (f y)).changeDev _)).2
    have u := g.test.tri x (k (f x)) y
    have v := g.test.tri (k (f x)) (k (f y)) y
    rw [transit_cycle g hf hk old x,zero_add] at u
    rw [g.test.sym (k (f y)) y,transit_cycle g hf hk old y,add_zero] at v
    exact u.trans v
  · intro x y
    have a' := (hf.short b (g (pt x) (pt y))).2
    have b' := (hk.short a (h (pt (rename e x)) (pt (rename e y)))).2
    unfold pt at a' b'
    rw [hf.label e,hf.label e] at a'
    rw [hk.label e.symm,hk.label e.symm] at b'
    exact le_antisymm a' b'
  intro x
  exact ⟨k x,congrArg Plane.pt (hk.dev x),transit_cycle h hk hf next x⟩

variable {D B : Complex V} {i j u v : V} {t : ℝ}

theorem transit_hinge {a : Finset V} (h : Hinge a {i,j} v) (g : Polygon D)
    (sub : flap a {i,j} v ⊆ D) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (onLine : dev p v = line (dev p i) (dev p j) t) :
    Nonempty (Transit D p ((D \ flap a {i,j} v) ∪ splitAt {a} {i,j} v) p) := by
  have vi : i ∈ ({i,j}:Finset V) := by simp
  have vj : j ∈ ({i,j}:Finset V) := by simp
  have ne : i≠j := by
    intro eq
    have q := h.two
    simp [eq] at q
  let w := blend (dirac i) (dirac j) t
  have st : Stellar {a} (dev p) {i,j} v w := by
    refine ⟨by simpa [vertices] using h.fresh,h.two.ge,⟨_,mem_singleton_self _,h.inc⟩,
      blend_simplex (dirac_mem vi) (dirac_mem vj) ⟨ht.1.le,ht.2.le⟩,?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|e
      · simpa [w,blend,dirac,ne] using sub_pos.mpr ht.2
      · rw [mem_singleton.mp e]
        simpa [w,blend,dirac,Ne.symm ne] using ht.1
    · unfold w
      rw [evaluate_blend,vertex_eval (dev p) vi,vertex_eval (dev p) vj,onLine]
  let R := D \ flap a {i,j} v
  have eq : R ∪ flap a {i,j} v = D := sdiff_union_of_subset sub
  have d : Polygon (R ∪ flap a {i,j} v) := eq.symm ▸ g
  have k := transit_swap (h.swap g sub st) (d.solid _) ((h.flip g sub st).disk.solid _)
    (st.flap_chord _) (st.chord (rail_rounded 0)) (st.flap_chord id) (st.chord rail_id)
  rw [sdiff_union_of_subset sub] at k
  exact k

theorem transit_quad (q : Quad D (dev p) i j u v t) :
    Nonempty (Transit D p (revised D i j u v) p) := by
  have h := transit_hinge q.hinge q.disk q.sub q.between q.on_side
  rw [Quad.pair_eq,q.split] at h
  exact h

theorem Stable.flips {X : Complex V → Prop} (w : Stable p X) (h : FlipRun p D B) : X B → X D := by
  induction h with
  | refl => exact id
  | more _ q _ _ ih =>
    obtain ⟨t⟩ := transit_quad q
    exact fun x => ih (w.change t x)

end Oct.Lattice.Germ
