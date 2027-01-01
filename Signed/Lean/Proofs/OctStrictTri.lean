import OctStrictNearby

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Direct.Tie
open Oct.Lattice Oct.Marked Oct.Motion.PlaneLift Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
local notation "Net" => List (Plane × Plane)
variable {s t : Finset Plane} {K L : Net}
open Oct.Arbor Oct.Arbor.Skeleton Oct.Motion
variable {M J : Type} [Fintype M] [Fintype J] {G : V → ℝ}

theorem cost_sides (cg : StrictCost G) (t : Skeleton M J) (p : Tree.Node M J → V) :
    weight (cost G) (t.sides p) = spend G (t.vec p) := by
  have h : weight (cost G) (t.sides p) =
      ∑ i, cost G (Plane.mk (p (t.parent i))) (Plane.mk (p (some i))) := by
    simp [weight,sides,Function.comp_def]
  rw [h]
  exact Finset.sum_congr rfl fun i _ =>
    symmetric cg (Plane.mk (p (t.parent i))) (Plane.mk (p (some i)))

variable {t : Skeleton M J} {f : Option M → Plane} {p : Tree.Node M J → Plane}

theorem cost_full (cg : StrictCost G) (ord : Ordered t K f p) : spend G (t.vec (coords p)) = weight (cost G) K := by
  rw [← cost_sides cg]
  simpa [weight,sides,coords,Function.comp_def] using ord.cost (symmetric cg)

theorem tie_formula [Nonempty J] (opt : Base s K) (cg : StrictCost G) (tie : LocalMin s K G)
    (ord : Ordered t K f p) (marks : univ.image f = s) :
    ∃ (R : Tree M J) (F : V → V) (τ : ℝ), R.outgoing=t.out ∧ Move F ∧
      0 ≤ τ ∧ τ ≤ 1 ∧ ∀ i, F ((p i).pt - (p none).pt) =
        R.nodePoint τ (N ∘ t.vec (coords p)) i := by
  apply t.strict_formula cg (p:=coords p)
  · intro e eq
    exact ord.distinct e (Plane.ext eq.symm)
  · rw [full_sites ord marks,full_mass ord,opt.primary]
  obtain ⟨ε,ep,low⟩ := tie
  refine ⟨ε,ep,?_⟩
  intro m small same
  have net := t.sides_network (perturbed (coords p) m)
  rw [perturbed_sites,full_sites ord marks] at net
  have test := low _ (sides_near ord ep m small) net (by rw [t.value_sides,t.perturbed_vec,same,full_mass ord])
  rwa [cost_sides cg,t.perturbed_vec,← cost_full cg ord] at test

theorem tie_full (many : 3 ≤ s.card) (opt : Base s K) (cg : StrictCost G) (tie : LocalMin s K G)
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
  exact ⟨f,t,p,names.distinct,names.marked,ord,tie_formula opt cg tie ord names.marked⟩

end Oct.Direct.Tie
#print axioms Oct.Direct.Tie.tie_full
