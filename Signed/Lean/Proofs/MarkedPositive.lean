import MarkedBridge

/-!
A positive polygon has injective affine charts on each face and on
the union of any two faces incident to an edge. This is independent of
the choice of a global orientation. In particular a lift over an embedded
triangulation is positive even if the source is revisited many times.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked

variable {V : Type*} [DecidableEq V] {T : Complex V} {p : V → Plane}
  {D : Complex (Copy V)} {a b : Finset (Copy V)}

def Adjacent (a b : Finset V) : Prop :=
  a=b ∨ ∃ e : Finset V, e.card=2 ∧ e ⊆ a ∧ e ⊆ b

def Positive (T : Complex V) (p : V → Plane) : Prop :=
  ∀ i j : Face T, Adjacent i.val j.val →
    ∀ x ∈ panel T i, ∀ y ∈ panel T j, develop T p x = develop T p y → x=y

theorem Sheet.union_inj (d : Sheet T D) (g : TriMesh T) (ha : a ∈ D) (hb : b ∈ D)
    (adj : Adjacent a b) : Set.InjOn Prod.fst ((a ∪ b : Finset (Copy V)) : Set (Copy V)) := by
  by_cases h : a=b
  · simpa only [h,Finset.union_self] using (d.inj g hb)
  obtain ⟨e,he,ea,eb⟩ := adj.resolve_left h
  have diff : source a ≠ source b := fun h' => h (d.faithful a ha b hb e he ea eb h')
  have sa := g.size _ (d.faces a ha)
  have sb := g.size _ (d.faces b hb)
  have suba : source a ⊆ source (a∪b) := source_mono Finset.subset_union_left
  have subb : source b ⊆ source (a∪b) := source_mono Finset.subset_union_right
  have gt : (source a).card < (source (a∪b)).card := by
    apply Finset.card_lt_card
    refine ⟨suba,fun hh => diff ?_⟩
    exact (Finset.eq_of_subset_of_card_le (subb.trans hh) (by omega)).symm
  have eab : e ⊆ a ∩ b := Finset.subset_inter ea eb
  have h₁ := Finset.card_le_card eab
  have h₂ := Finset.card_union_add_card_inter a b
  have h₃ := d.polygon.card a ha
  have h₄ := d.polygon.card b hb
  have h₅ : (source (a∪b)).card ≤ (a∪b).card := Finset.card_image_le
  apply Finset.card_image_iff.mp
  change (source (a∪b)).card = (a∪b).card
  omega

/-- Recover plane barycentric coordinates, retaining equality of all
coefficients on a larger patch on which the vertex map stays injective. -/
theorem Sheet.recover (d : Sheet T D) (p : V → Plane) (ha : a ∈ D)
    {s : Finset (Copy V)} (sub : a ⊆ s) (inj : Set.InjOn Prod.fst (s : Set (Copy V)))
    (x : Point D) (hx : x.val ∈ simplex a) :
    ∃ u : Point T, develop T p u = develop D (pull p) x ∧ ∀ i ∈ s, u.val i.1 = x.val i := by
  classical
  let w : V → ℝ := fun v => if hv : ∃ i ∈ s, i.1=v then x.val hv.choose else 0
  have onS (i : Copy V) (hi : i ∈ s) : w i.1 = x.val i := by
    have hv : ∃ j ∈ s, j.1 = i.1 := ⟨i,hi,rfl⟩
    simp only [w,dite_eq_left hv]
    exact congrArg x.val (inj hv.choose_spec.1 hi hv.choose_spec.2)
  have ha' := d.faces _ ha
  have inj' : Set.InjOn Prod.fst (a : Set (Copy V)) := inj.mono sub
  have hw : w ∈ simplex (source a) := by
    refine ⟨?_,?_,?_⟩
    · intro i
      unfold w
      split
      · exact hx.1 _
      · exact le_rfl
    · intro v hv
      unfold w
      split
      next h =>
        exact hx.2.1 _ (fun k => hv (Finset.mem_image.mpr ⟨_,k,h.choose_spec.2⟩))
      · rfl
    · rw [source,Finset.sum_image inj']
      exact (Finset.sum_congr rfl (fun i hi => onS i (sub hi))).trans hx.2.2
  refine ⟨⟨w,_,ha',hw⟩,?_,onS⟩
  change evaluate p (vertices T) w = evaluate (pull p) (vertices D) x.val
  rw [← evaluate_subset p (in_vertices ha') hw, ← evaluate_subset _ (in_vertices ha) hx]
  apply Plane.ext
  simp only [evaluate,source,Finset.sum_image inj']
  exact Finset.sum_congr rfl (fun i hi => by rw [onS i (sub hi)];rfl)

theorem Sheet.positive (d : Sheet T D) (g : TriMesh T) (emb : Embedded T p) :
    Positive D (pull p) := by
  intro i j adj x hx y hy eq
  have inj := d.union_inj g i.property j.property adj
  obtain ⟨u,hu,eu⟩ := d.recover p i.property Finset.subset_union_left inj x hx
  obtain ⟨v,hv,ev⟩ := d.recover p j.property Finset.subset_union_right inj y hy
  have uv := emb (hu.trans (eq.trans hv.symm))
  subst v
  apply Subtype.ext
  funext t
  by_cases ht : t ∈ i.val ∪ j.val
  · exact (eu _ ht).symm.trans (ev _ ht)
  · exact (hx.2.1 t (fun h => ht (Finset.mem_union_left _ h))).trans
      (hy.2.1 t (fun h => ht (Finset.mem_union_right _ h))).symm

theorem Positive.separates (h : Positive T p) {x y : Point T} {l : List (Face T)} {c : ℝ}
    (r : Route (panel T) (develop T p) x y l c) (e : c=0) : x=y := by
  induction r with
  | nil => rfl
  | @step x z y l c i hx hz tail ih =>
    have hc := dist_nonneg.trans tail.chord
    have hd : 0 ≤ dist (develop T p x) (develop T p z) := dist_nonneg
    have he : develop T p x = develop T p z := dist_eq_zero.mp (by linarith)
    exact (h i i (Or.inl rfl) x hx z hz he).trans (ih (by linarith))

theorem Polygon.dist_zero (g : Polygon T) (h : Positive T p) (x y : Point T) :
    pathDist T p x y = 0 ↔ x=y := by
  constructor
  · intro he
    obtain ⟨_,_,r⟩ := g.attained p x y
    exact h.separates r he
  · rintro rfl
    exact le_antisymm (Route.nil (face:=panel T) (dev:=develop T p) x).bound
      (g.joined p x x).nonneg

end Oct.Marked
