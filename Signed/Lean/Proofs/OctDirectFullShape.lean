import OctDirectReduced
import OctDirectPlane
import OctDirectStar
import OctListing

/-! Recover a rooted trivalent skeleton from a chosen network, with both costs. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Direct
open Oct.Marked Oct.Lattice Oct.Arbor Oct.Arbor.Skeleton Oct.Motion Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K : Net} {M J : Type} [Fintype M] [Fintype J]

def coords (p : Tree.Node M J → Plane) : Tree.Node M J → V := Plane.pt ∘ p

theorem chord_sides (t : Skeleton M J) (p : Tree.Node M J → V) :
    weight chord (t.sides p) = spend Eucl (t.vec p) := by
  have h : weight chord (t.sides p) =
      ∑ i, chord (Plane.mk (p (t.parent i))) (Plane.mk (p (some i))) := by
    simp [weight,sides,Function.comp_def]
  rw [h]
  exact Finset.sum_congr rfl fun i _ =>
    chord_travel.sym (Plane.mk (p (t.parent i))) (Plane.mk (p (some i)))

variable {t : Skeleton M J} {f : Option M → Plane} {p : Tree.Node M J → Plane}

omit [Fintype J] in
theorem full_sites (ord : Ordered t K f p) (marks : univ.image f = s) :
    siteSet (coords p) = s := by
  rw [← marks,siteSet]
  simp only [coords,Function.comp_apply,ord.marks]

theorem full_mass (ord : Ordered t K f p) : mass (t.vec (coords p)) = weight dist K := by
  rw [← t.value_sides]
  simpa [weight,sides,coords,Function.comp_def] using ord.cost (d:=dist) dist_comm

theorem full_spend (ord : Ordered t K f p) : spend Eucl (t.vec (coords p)) = weight chord K := by
  rw [← chord_sides]
  simpa [weight,sides,coords,Function.comp_def] using ord.cost chord_travel.sym

theorem full_formula [Nonempty J] (opt : Chosen dist chord s K)
    (ord : Ordered t K f p) (marks : univ.image f = s) :
    ∃ (R : Tree M J) (F : V → V) (τ : ℝ), R.outgoing=t.out ∧ Move F ∧
      0 ≤ τ ∧ τ ≤ 1 ∧ ∀ i, F ((p i).pt - (p none).pt) =
        R.nodePoint τ (N ∘ t.vec (coords p)) i := by
  apply t.planar_formula (p:=coords p)
  · intro e eq
    exact ord.distinct e (Plane.ext eq.symm)
  · rw [full_sites ord marks,full_mass ord,opt.primary]
  refine ⟨1,zero_lt_one,?_⟩
  intro m _ same
  have net := t.sides_network (perturbed (coords p) m)
  rw [perturbed_sites,full_sites ord marks] at net
  have cost := opt.secondary _ net (by rw [t.value_sides,t.perturbed_vec,same,full_mass ord,opt.primary])
  rwa [chord_sides,t.perturbed_vec,← full_spend ord] at cost

def FullPlacement (s : Finset Plane) (K : Net) :=
  ∃ (f : Option (Fin (s.card-1)) → Plane)
    (t : Skeleton (Fin (s.card-1)) (Fin (s.card-2)))
    (p : Tree.Node (Fin (s.card-1)) (Fin (s.card-2)) → Plane),
    Function.Injective f ∧ univ.image f = s ∧ Ordered t K f p ∧
    ∃ (R : Tree (Fin (s.card-1)) (Fin (s.card-2))) (F : V → V) (τ : ℝ),
      R.outgoing=t.out ∧ Move F ∧ 0 ≤ τ ∧ τ ≤ 1 ∧
      ∀ i, F ((p i).pt - (p none).pt) = R.nodePoint τ (N ∘ t.vec (coords p)) i

theorem trivalent_full (many : 3 ≤ s.card) (opt : Chosen dist chord s K)
    (tri : Trivalent s K) : FullPlacement s K := by
  let M := Fin (s.card-1)
  let J := Fin (s.card-2)
  let _ : Nonempty J := ⟨⟨0,by omega⟩⟩
  let a : Option M ≃ ↥s := Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_coe,Fintype.card_fin];omega)
  let f : Option M → Plane := fun i => (a i).val
  have names : Names s K f := by
    refine ⟨tri,Subtype.val_injective.comp a.injective,?_⟩
    ext x
    constructor
    · rintro m
      obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact (a i).property
    intro hx
    exact mem_image.mpr ⟨a.symm ⟨x,hx⟩,mem_univ _,by simp [f]⟩
  have cnt : Fintype.card J = Fintype.card M - 1 := by
    simp only [M,J,Fintype.card_fin];omega
  obtain ⟨t,p,ord⟩ := names.fix_count cnt
  exact ⟨f,t,p,names.distinct,names.marked,ord,full_formula opt ord names.marked⟩

end Oct.Direct

#print axioms Oct.Direct.full_formula
#print axioms Oct.Direct.trivalent_full
