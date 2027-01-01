import MarkedConvexPositive

/-!
Only the transitivity of strict radial order at an exposed vertex is
needed. Minimizing the number of faces at that vertex among all positive
equivalent disks removes all strict left turns in the neighbour chain.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {D B : Complex V} {p : V → Plane} {q a b c : V}

/-- Transitivity of orientation on all rays from q to developed labels. -/
def Sector (U : Finset V) (p : V → Plane) (q : V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, 0 < turn (p q) (p a) (p b) →
    0 < turn (p q) (p b) (p c) → 0 < turn (p q) (p a) (p c)

omit [DecidableEq V] in
theorem Sector.mono {U W : Finset V} (s : Sector U p q) (sub : W ⊆ U) :
    Sector W p q :=
  fun _ ha _ hb _ hc => s _ (sub ha) _ (sub hb) _ (sub hc)

structure Ray (D : Complex V) (p : V → Plane) (q a b : V) : Prop where
  face : tri q a b ∈ D
  area : 0 < turn (p q) (p a) (p b)

theorem Ray.labels (r : Ray D p q a b) :
    q ∈ vertices D ∧ a ∈ vertices D ∧ b ∈ vertices D := by
  have sub := in_vertices r.face
  exact ⟨sub (by simp [tri]),sub (by simp [tri]),sub (by simp [tri])⟩

theorem Ray.extendTo (r : Ray B p q a b) (sub : B ⊆ D) : Ray D p q a b :=
  ⟨sub r.face,r.area⟩

theorem tri_tail (q a b : V) : tri q b a = tri q a b := by ext;simp [tri];grind

def LeftFree (D : Complex V) (p : V → Plane) (q : V) : Prop :=
  ∀ a b c, Ray D p q a b → Ray D p q b c → turn (p a) (p b) (p c) ≤ 0

theorem LeftFree.restrict (s : LeftFree D p q) (sub : B ⊆ D) : LeftFree B p q :=
  fun _ _ _ r t => s _ _ _ (r.extendTo sub) (t.extendTo sub)

theorem straighten (g : Polygon D) (h : Positive D p) (sector : Sector (vertices D) p q) :
    ∃ B : Complex V, SameDisk D B p ∧ Positive B p ∧ LeftFree B p q := by
  let family := (vertices D).powerset.powerset.filter fun B => SameDisk D B p ∧ Positive B p
  have member {B : Complex V} (s : SameDisk D B p) (ok : Positive B p) : B ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,s,ok⟩
    intro a ha
    rw [mem_powerset,s.boundary.same]
    exact in_vertices ha
  have ne : family.Nonempty := ⟨_,member (SameDisk.refl g p) h⟩
  obtain ⟨B,hb,least⟩ := family.exists_min_image (fun B => (spokes B q).card) ne
  obtain ⟨_,same,ok⟩ := mem_filter.mp hb
  refine ⟨B,same,ok,?_⟩
  rw [same.boundary.same] at sector
  intro a b c r t
  by_contra! left
  have outer := sector a r.labels.2.1 b r.labels.2.2 c t.labels.2.2 r.area t.area
  have z : Cross B p q b c a :=
    ⟨same.disk,t.face,by rw [tri_tail];exact r.face,
      ⟨t.area,by rw [← turn_rotate];exact r.area,outer,left⟩⟩
  exact (not_le.mpr z.descent) (least _ (member (same.trans z.same) (z.positive ok)))

end Oct.Marked
