import MarkedFlap

/-!
A replacement rule in an arbitrary context R. A whole patch P and its
replacement Q need not have the same triangulation. They must have the
same developed region and both be intrinsically chordal. Along the
interface each old contact must also be a new contact. This is checked
on finite vertex sets, not by assuming a map of metric quotients.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset

variable {V E : Type*} [DecidableEq V] [PseudoMetricSpace E]
  {P Q R D : Complex V} {p : V → Plane} {f : Plane → E}

theorem realize_union {z : V → ℝ} :
    z ∈ realization (R ∪ P) ↔ z ∈ realization R ∨ z ∈ realization P := by
  simp only [realization,Set.mem_ofPred_eq,mem_union]
  grind

omit [DecidableEq V] in
theorem realize_mono (h : P ⊆ D) : realization P ⊆ realization D := by
  rintro x ⟨a,ha,hx⟩
  exact ⟨a,h ha,hx⟩

def includePoint (h : P ⊆ D) (x : Point P) : Point D := ⟨x.val,realize_mono h x.property⟩

theorem same_development (p : V → Plane) {x : Point D} {y : Point P}
    (e : x.val=y.val) : develop D p x = develop P p y := by
  have h₁ := evaluate_subset p (Finset.subset_union_left (s₂:=vertices P)) (simplex_point x)
  have h₂ := evaluate_subset p (Finset.subset_union_right (s₁:=vertices D)) (simplex_point y)
  rw [e] at h₁
  change evaluate p (vertices D) x.val = _
  rw [e]
  exact h₁.trans h₂.symm

theorem Route.inclusion {x y : Point P} {l : List (Face P)} {c : ℝ}
    (r : Route (panel P) (f ∘ develop P p) x y l c) (sub : P ⊆ D) :
    ∃ k, Route (panel D) (f ∘ develop D p)
      (includePoint sub x) (includePoint sub y) k c := by
  induction r with
  | nil => exact ⟨[],.nil _⟩
  | @step x z y l c i hx hz _ ih =>
    obtain ⟨k,r⟩ := ih
    have t := Route.step (x:=includePoint sub x) (z:=includePoint sub z)
      ⟨i.val,sub i.property⟩ hx hz r
    have ex : develop D p (includePoint sub x) = develop P p x := same_development p rfl
    have ez : develop D p (includePoint sub z) = develop P p z := same_development p rfl
    simp only [Function.comp_apply,ex,ez] at t
    exact ⟨_,t⟩

theorem chordal.inside (g : chordal P p f) (sub : P ⊆ D)
    {x y : Point D} (hx : x.val ∈ realization P) (hy : y.val ∈ realization P) :
    ∃ l, Route (panel D) (f ∘ develop D p) x y l
      (dist (f (develop D p x)) (f (develop D p y))) := by
  let x' : Point P := ⟨x.val,hx⟩
  let y' : Point P := ⟨y.val,hy⟩
  obtain ⟨_,k⟩ := g x' y'
  rw [same_development (x:=x) (y:=x') p rfl,same_development (x:=y) (y:=y') p rfl]
  exact k.inclusion sub

/-- Every contact of an outside triangle with the original patch lies
on some triangle of the replacement. No convexity is required outside. -/
def Interface (R P Q : Complex V) : Prop :=
  ∀ a ∈ R, ∀ b ∈ P, ∃ c ∈ Q, a ∩ b ⊆ c

theorem Interface.compatible (h : Interface R P Q) {z : V → ℝ}
    (hr : z ∈ realization R) (hp : z ∈ realization P) : z ∈ realization Q := by
  obtain ⟨a,ha,u⟩ := hr
  obtain ⟨b,hb,v⟩ := hp
  obtain ⟨c,hc,k⟩ := h a ha b hb
  have sub : z ∈ simplex (a∩b) := by
    apply shrink_simplex inter_subset_left u
    intro i hi
    by_cases ia : i ∈ a
    · exact v.2.1 _ fun ib => hi (mem_inter.mpr ⟨ia,ib⟩)
    · exact u.2.1 _ ia
  exact ⟨c,hc,simplex_subset k sub⟩

structure Replacement (R P Q : Complex V) (p : V → Plane)
    (r : Point (R ∪ P) → Point (R ∪ Q)) : Prop where
  dev : ∀ x, develop (R ∪ Q) p (r x) = develop (R ∪ P) p x
  fixed : ∀ x, x.val ∈ realization (R ∪ Q) → (r x).val=x.val
  patch : ∀ x, x.val ∈ realization P → (r x).val ∈ realization Q

theorem Interface.replace (h : Interface R P Q) (cover : region P p ⊆ region Q p) :
    ∃ r, Replacement R P Q p r := by
  have pick (x : Point (R ∪ P)) : ∃ y : Point (R ∪ Q),
      develop (R ∪ Q) p y = develop (R ∪ P) p x ∧
      (x.val ∈ realization (R ∪ Q) → y.val=x.val) ∧
      (x.val ∈ realization P → y.val ∈ realization Q) := by
    by_cases loc : x.val ∈ realization (R ∪ Q)
    · refine ⟨⟨x.val,loc⟩,same_development p rfl,fun _ => rfl,?_⟩
      intro hp
      exact (realize_union.mp loc).elim (fun hr => h.compatible hr hp) id
    · have nr : x.val ∉ realization R := fun k => loc (realize_union.mpr (Or.inl k))
      have hp := (realize_union.mp x.property).resolve_left nr
      have inP : develop (R ∪ P) p x ∈ region P p :=
        ⟨⟨x.val,hp⟩,same_development p rfl⟩
      obtain ⟨y,e⟩ := cover inP
      exact ⟨includePoint subset_union_right y,(same_development (x:=includePoint (D:=R ∪ Q) subset_union_right y) (y:=y) p rfl).trans e,
        fun k => (loc k).elim,fun _ => y.property⟩
  choose r dev fix patch using pick
  exact ⟨r,dev,fix,patch⟩

variable {r : Point (R ∪ P) → Point (R ∪ Q)}

theorem Replacement.short (h : Replacement R P Q p r) (g : chordal Q p f)
    {x y : Point (R ∪ P)} (j : Joined (panel (R ∪ P)) (f ∘ develop (R ∪ P) p) x y) :
    Joined (panel (R ∪ Q)) (f ∘ develop (R ∪ Q) p) (r x) (r y) ∧
    intrinsic (panel (R ∪ Q)) (f ∘ develop (R ∪ Q) p) (r x) (r y) ≤
    intrinsic (panel (R ∪ P)) (f ∘ develop (R ∪ P) p) x y := by
  apply j.short_map r
  intro i x y hx hy
  have path : ∃ l, Route (panel (R ∪ Q)) (f ∘ develop (R ∪ Q) p) (r x) (r y) l
      (dist (f (develop (R ∪ Q) p (r x))) (f (develop (R ∪ Q) p (r y)))) := by
    rcases mem_union.mp i.property with hi|hi
    · have sx : (r x).val ∈ simplex i.val := by
        rw [h.fixed _ ⟨_,mem_union_left _ hi,hx⟩]
        exact hx
      have sy : (r y).val ∈ simplex i.val := by
        rw [h.fixed _ ⟨_,mem_union_left _ hi,hy⟩]
        exact hy
      exact ⟨[⟨_,mem_union_left _ hi⟩],Route.one _ sx sy⟩
    · exact g.inside subset_union_right (h.patch _ ⟨_,hi,hx⟩) (h.patch _ ⟨_,hi,hy⟩)
  obtain ⟨l,k⟩ := path
  rw [h.dev,h.dev] at k
  exact ⟨k.joined,k.bound⟩

end Oct.Marked
