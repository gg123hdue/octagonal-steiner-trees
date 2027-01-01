import MarkedCarried
import MarkedAvoid

/-!
A surviving affine strand gives a finite itinerary in the retained
complex itself, with the same strictly convex test cost. No regularity
assumption on the retained complex is needed.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted
open Oct.Extremal (dev)

variable {V : Type} [DecidableEq V] {T : Mesh V} {p : V → XY} {C : Complex V}
  {x y : T.Pt} {γ : ℝ → T.Pt} {x' y' : Point C}

theorem kept_arm (g : Strand T p x y γ)
    (hx : x'.val = x.val) (hy : y'.val = y.val)
    (keep : ∀ t ∈ Set.Icc (0:ℝ) 1, (γ t).val ∈ realization C) :
    gauge C p x' y' ≤ Smooth.G 0 (T.coords p x - T.coords p y) := by
  classical
  let X : Plane := ⟨T.coords p x⟩
  let Y : Plane := ⟨T.coords p y⟩
  let φ := Rounded.ofPlane 0
  let L (t : ℝ) : Point C := if h : t ∈ Set.Icc (0:ℝ) 1 then
    ⟨(γ t).val,keep t h⟩ else x'
  have same (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : (L t).val = (γ t).val := by simp only [L,dite_eq_left ht]
  have eq (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : develop C (dev p) (L t) = line X Y t := by
    rw [same_development (x:=L t) (y:=γ t) (dev p) (same t ht)]
    apply Plane.ext
    change T.coords p (γ t) = T.coords p x + t • (T.coords p y - T.coords p x)
    rw [g.line t ht]
    unfold mix
    module
  let R (i : Face C) := Set.Icc (0:ℝ) 1 ∩ γ ⁻¹' {x | x.val ∈ simplex i.val}
  have closed (i : Face C) : IsClosed (R i) :=
    g.cont.preimage_isClosed_of_isClosed isClosed_Icc
      ((closed_simplex _).preimage continuous_subtypeVal)
  have cover (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : ∃ i, t ∈ R i := by
    obtain ⟨i,hi,h⟩ := keep t ht
    exact ⟨⟨i,hi⟩,ht,h⟩

  have enter (t) (i : Face C) (h : t ∈ R i) : L t ∈ panel C i := by
    change (L t).val ∈ simplex i.val
    rw [same t h.1]
    exact h.2
  let P (t : ℝ) := ∃ b, Route (panel C) (φ ∘ develop C (dev p))
    x' (L t) b (dist (φ X) (φ (line X Y t)))
  have start : P 0 := by
    have e : L 0 = x' := Subtype.ext ((same _ ⟨le_rfl,zero_le_one⟩).trans
      (by rw [g.start,hx]))
    unfold P
    rw [e,line_zero,dist_self]
    exact ⟨_,.nil _⟩
  have step (t u : ℝ) (l : 0≤t) (tu : t<u) (r : u≤1)
      (i : Face C) (s : t ∈ R i) (k : u ∈ R i) (pt : P t) : P u := by
    obtain ⟨b,path⟩ := pt
    have link := path.append (Route.one i (enter _ i s) (enter _ i k))
    rw [Function.comp_apply,Function.comp_apply,eq t s.1,eq u k.1] at link
    unfold P
    rw [rail_rounded 0 X Y _ _ l tu r]
    exact ⟨_,link⟩
  obtain ⟨b,path⟩ := across_interval R closed cover P start step
  have e : L 1 = y' := Subtype.ext ((same _ ⟨zero_le_one,le_rfl⟩).trans
    (by rw [g.finish,hy]))
  rw [e,line_one] at path
  exact path.bound

variable {M J : Type} [Fintype M] [Fintype J] [Finite V]
  {A : Tree M J} {m : Option M ↪ V} {f : Tree.Node M J → T.Pt}
  {q a b z : V} {d t : ℝ} {l : M ⊕ J → ℝ}

def keepMark (T : Mesh V) (m : Option M ↪ V) (no : ∀ i, m i ≠ q) :
    Option M → Label (trim T.faces q) :=
  fun i => ⟨m i,by rw [trim_vertices];exact mem_erase.mpr ⟨no i,T.full _⟩⟩

theorem fan_carry (fan : Fan (Mesh.placement p) q (spokes T.faces q) a b z d)
    (s : Sector (vertices T.faces) (Mesh.placement p) q)
    (h : Fixed A T m p t l f)
    (hp : Positive T.faces (Mesh.placement p)) (lo : 0 ≤ t) (hi : t ≤ 1)
    (nn : ∀ e, 0 ≤ l e) (no : ∀ i, m i ≠ q) :
    ∃ u, Carried A (trim T.faces q) (keepMark T m no) p t l u ∧
      ∀ i, (u i).val = (f i).val := by
  obtain ⟨points,arms⟩ := fan_avoids fan s h hp lo hi nn no
  let u := fun i => (⟨(f i).val,trim_realize (f i).property (points i)⟩ : Point (trim T.faces q))
  refine ⟨u,⟨?_,?_,?_⟩,fun _ => rfl⟩
  · intro i
    apply Subtype.ext
    change (f (leaf i)).val = _
    rw [h.placed]
    rfl
  · intro i
    rw [same_development (x:=u i) (y:=f i) (dev p) rfl]
    exact h.coords i
  · intro e
    obtain ⟨γ,g⟩ := h.visible hp e
    refine (kept_arm (x':=u _) (y':=u _) g rfl rfl ?_).trans_eq
      ((h.tight e).symm.trans (h.chord e))
    exact fun r hr => trim_realize (γ r).property (arms e γ g r hr)

end Oct.Marked
