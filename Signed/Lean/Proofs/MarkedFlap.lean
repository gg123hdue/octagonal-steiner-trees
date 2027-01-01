import MarkedRail

/-!
In the old diagonal patch the flat triangle is a flap on a full side s
of the other triangle a. Project the flap onto s with a zero-cost step.
This argument does not require any nondegeneracy of a.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset

variable {V E : Type*} [DecidableEq V] [PseudoMetricSpace E]
  {a s : Finset V} {v : V} {p : V → Plane} {w : V → ℝ}

def flap (a s : Finset V) (v : V) : Complex V := {insert v s,a}

theorem mem_base : a ∈ flap a s v := by simp [flap]

theorem mem_lip : insert v s ∈ flap a s v := by simp [flap]

theorem Stellar.single_sub (h : Stellar {a} p s v w) : s ⊆ a := by
  simpa [vertices] using h.sub

theorem Stellar.patch_vertices (h : Stellar {a} p s v w) :
    vertices (flap a s v) = vertices (splitAt {a} s v) := by
  rw [h.vertex]
  ext z
  simp only [mem_vertices,flap,mem_insert,mem_singleton]
  have sub : ∀ x ∈ s, x ∈ a := fun _ hx => h.single_sub hx
  grind

theorem Stellar.flatten (h : Stellar {a} p s v w) (f : Plane → E) (x : Point (flap a s v)) :
    ∃ y : Point (flap a s v), y.val ∈ simplex a ∧
      develop (flap a s v) p y = develop (flap a s v) p x ∧
      ∃ l, Route (panel (flap a s v)) (f ∘ develop (flap a s v) p) x y l 0 := by
  obtain ⟨b,hb,hx⟩ := x.property
  rcases mem_insert.mp hb with eq|eq
  · subst b
    let z := merge v w x.val
    have hz : z ∈ simplex s := by
      have pos : ∀ i, 0 ≤ z i := by
        intro i
        dsimp only [z,merge]
        split
        · exact le_rfl
        · exact add_nonneg (hx.1 _) (mul_nonneg (hx.1 _) (h.coeff.1 _))
      have zero : ∀ i, i ∉ s → z i = 0 := by
        intro i hi
        by_cases he : i=v
        · simp [z,merge,he]
        · have hn : i ∉ insert v s := by simp [he,hi]
          simp [z,merge,hx.2.1 i hn,h.coeff.2.1 i hi]
      have sum : ∑ i ∈ vertices {a}, z i = 1 := by
        rw [show z = merge v w x.val from rfl,h.total,← h.patch_vertices]
        exact (simplex_point x).2.2
      exact ⟨pos,zero,(sum_subset h.sub (fun i _ hi => zero i hi)).trans sum⟩
    have ya := simplex_subset h.single_sub hz
    let y : Point (flap a s v) := ⟨z,a,mem_base,ya⟩
    have e : develop (flap a s v) p y = develop (flap a s v) p x := by
      have sub : vertices {a} ⊆ vertices (flap a s v) := by
        simpa [vertices] using (in_vertices (a:=a) (D:=flap a s v) mem_base)
      change evaluate p (vertices (flap a s v)) z = evaluate p (vertices (flap a s v)) x.val
      rw [← evaluate_subset p sub (simplex_subset h.sub hz),h.patch_vertices]
      exact h.value x.val
    have yi : y.val ∈ simplex (insert v s) := simplex_subset (subset_insert _ _) hz
    have route := Route.one (face:=panel (flap a s v)) (dev:=f ∘ develop (flap a s v) p)
      (x:=x) (y:=y) ⟨insert v s,mem_lip⟩ hx yi
    simp only [Function.comp_apply,e,dist_self] at route
    exact ⟨y,ya,e,_,route⟩
  · rw [mem_singleton.mp eq] at hx
    exact ⟨x,hx,rfl,[],.nil x⟩

theorem Stellar.flap_chord (h : Stellar {a} p s v w) (f : Plane → E) :
    chordal (flap a s v) p f := by
  intro x y
  obtain ⟨u,hu,eu,_,r⟩ := h.flatten f x
  obtain ⟨z,hz,ez,_,t⟩ := h.flatten f y
  have k := Route.one (face:=panel (flap a s v)) (dev:=f ∘ develop (flap a s v) p)
    (x:=u) (y:=z) ⟨a,mem_base⟩ hu hz
  have path := (r.append k).append t.reverse
  simp only [Function.comp_apply,eu,ez,zero_add,add_zero] at path
  exact ⟨_,path⟩

theorem Stellar.patch_region (h : Stellar {a} p s v w) :
    region (flap a s v) p = region (splitAt {a} s v) p := by
  rw [h.region_eq]
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,hy,e,_⟩ := h.flatten id x
    exact hull_region (mem_singleton_self _) ⟨_,hy,
      (evaluate_subset p (in_vertices mem_base) hy).trans e⟩
  · intro hz
    obtain ⟨b,hb,hx⟩ := region_cover hz
    rw [mem_singleton.mp hb] at hx
    exact hull_region mem_base hx

end Oct.Marked
