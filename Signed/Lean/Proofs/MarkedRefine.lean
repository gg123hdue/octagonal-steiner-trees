import MarkedViolation

/-!
Deleting a segment already contained in a triangle leaves unchanged the
intrinsic geometry and any strict violation, for any comparison norm.
The finite family of faces may include repeated constraints in this step.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical
variable {V E : Type*} [DecidableEq V] [PseudoMetricSpace E]
  {P Q R D B : Complex V} {p : V → Plane} {f : Plane → E}
  {α : ℝ} {m : ℕ}

def Covers (D B : Complex V) : Prop := ∀ b ∈ B, ∃ a ∈ D, b ⊆ a

theorem Covers.vert (h : Covers D B) : vertices B ⊆ vertices D := by
  intro i hi
  obtain ⟨b,hb,k⟩ := mem_vertices.mp hi
  obtain ⟨a,ha,sub⟩ := h _ hb
  exact mem_vertices.mpr ⟨_,ha,sub k⟩

omit [DecidableEq V] in
theorem Covers.points (h : Covers D B) : realization B ⊆ realization D := by
  rintro x ⟨b,hb,u⟩
  obtain ⟨a,ha,sub⟩ := h _ hb
  exact ⟨a,ha,simplex_subset sub u⟩

def Covers.up (h : Covers D B) (x : Point B) : Point D := ⟨x.val,h.points x.property⟩

theorem Covers.short (h : Covers D B) {x y : Point B}
    (j : Joined (panel B) (f ∘ develop B p) x y) :
    Joined (panel D) (f ∘ develop D p) (h.up x) (h.up y) ∧
    intrinsic (panel D) (f ∘ develop D p) (h.up x) (h.up y) ≤
      intrinsic (panel B) (f ∘ develop B p) x y := by
  apply j.short_map h.up
  intro i x y hx hy
  obtain ⟨a,ha,sub⟩ := h _ i.property
  have k := Route.one (face:=panel D) (dev:=f ∘ develop D p) (x:=h.up x) (y:=h.up y)
    ⟨a,ha⟩ (simplex_subset sub hx) (simplex_subset sub hy)
  simp only [Function.comp_apply,same_development (x:=h.up x) (y:=x) p rfl,
    same_development (x:=h.up y) (y:=y) p rfl] at k
  exact ⟨k.joined,k.bound⟩

theorem Covers.solid (h : Covers D B) (k : Covers B D) (g : Solid B p) : Solid D p :=
  fun x y => (h.short (f:=id) (g (k.up x) (k.up y))).1

theorem Covers.violation (h : Covers D B) (k : Covers B D) (g : Solid B p)
    (nn : 0 ≤ α) (bad : Violation B p f α m) : Violation D p f α m := by
  have dg := h.solid k g
  have eq := Subset.antisymm h.vert k.vert
  obtain ⟨A,n,lt⟩ := bad
  let M := A.image (rename eq)
  have price : MST.price (wire B p f) A ≤ MST.price (wire D p f) M := by
    rw [← rename_image eq A]
    apply MST.price_map (dg.wire_sym f) (g.wire_sym f)
    intro i j
    exact (k.short ((dg (asPoint D i) (asPoint D j)).changeDev (f ∘ develop D p))).2
  obtain ⟨K,net,c⟩ := g.minimum A
  have cost := dg.project_net (r:=h.up) (q:=rename eq) A net (fun _ => rfl)
  refine ⟨M,card_image_le.trans n,lt_of_le_of_lt (cost.trans ?_)
    (lt_of_lt_of_le lt (mul_le_mul_of_nonneg_left price nn))⟩
  rw [← c]
  exact weight_mono _ _ fun _ _ => (h.short (f:=id) (g _ _)).2

theorem Swap.forward (h : Swap R P Q p) (g : Solid (R ∪ P) p)
    (k : Solid (R ∪ Q) p) (old : chordal P p f) (new : chordal Q p id)
    (nn : 0 ≤ α) (bad : Violation (R ∪ P) p f α m) : Violation (R ∪ Q) p f α m := by
  obtain ⟨u,hu⟩ := h.toQ.replace h.cover.subset
  obtain ⟨v,hv⟩ := h.toP.replace h.cover.symm.subset
  obtain ⟨A,n,lt⟩ := bad
  let e := h.vertices_eq
  let M := A.image (rename e)
  have price : MST.price (wire (R ∪ P) p f) A ≤ MST.price (wire (R ∪ Q) p f) M := by
    rw [← rename_image e A]
    apply MST.price_map (k.wire_sym f) (g.wire_sym f)
    intro i j
    have step := (hv.short old ((k (asPoint _ i) (asPoint _ j)).changeDev
      (f ∘ develop (R ∪ Q) p))).2
    rw [hv.label e.symm,hv.label e.symm] at step
    exact step
  obtain ⟨K,net,c⟩ := g.minimum A
  have cost := k.project_net A net (hu.label e)
  refine ⟨M,card_image_le.trans n,lt_of_le_of_lt (cost.trans ?_)
    (lt_of_lt_of_le lt (mul_le_mul_of_nonneg_left price nn))⟩
  rw [← c]
  exact weight_mono _ _ fun _ _ => (hu.short new (g _ _)).2

end Oct.Marked
