import MarkedThreadForm

/-! Mark-to-mark distances and all-label bottlenecks both increase
weakly when the unused part of a disk is discarded. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Extremal Oct.MST Finset
variable {M V : Type} [DecidableEq V] {p : V → XY}
  {D B C : Complex V} {a : Option M → Label D} {b : Option M → Label B}
  {c : Option M → Label C}

structure Tracks (D B : Complex V) (p : V → XY) (a : Option M → Label D)
    (b : Option M → Label B) : Prop where
  dist : ∀ i j, labelDist D (dev p) (a i) (a j) ≤ labelDist B (dev p) (b i) (b j)
  bottle : ∀ i j, MST.bottle (labelDist D (dev p)) (a i) (a j) ≤
    MST.bottle (labelDist B (dev p)) (b i) (b j)

namespace Tracks
theorem refl (D : Complex V) (p : V → XY) (a : Option M → Label D) : Tracks D D p a a :=
  ⟨fun _ _ => le_rfl,fun _ _ => le_rfl⟩

theorem trans (g : Tracks D B p a b) (h : Tracks B C p b c) : Tracks D C p a c :=
  ⟨fun _ _ => (g.dist _ _).trans (h.dist _ _),fun _ _ => (g.bottle _ _).trans (h.bottle _ _)⟩

theorem back (g : Solid D (dev p)) (r : Label B → Label D)
    (short : ∀ i j, labelDist D (dev p) (r i) (r j) ≤ labelDist B (dev p) i j)
    (zero : ∀ i, labelDist D (dev p) (a i) (r (b i)) = 0) : Tracks D B p a b := by
  let d := labelDist D (dev p)
  have nn (i j) : 0 ≤ d i j := (g _ _).nonneg
  have tri (i j k) : d i k ≤ d i j + d j k := g.travel.tri _ _ _
  have z (i) : d (a i) (r (b i)) = 0 := zero i
  have v (i) : d (r (b i)) (a i) = 0 := (g.travel.sym _ _).trans (zero i)
  constructor
  · intro i j
    change d (a i) (a j) ≤ _
    have l := tri (a i) (r (b i)) (a j)
    have e := tri (r (b i)) (r (b j)) (a j)
    rw [z,zero_add] at l
    rw [v,add_zero] at e
    exact l.trans (e.trans (short _ _))
  · intro i j
    have pos := bottle_nonneg (labelDist B (dev p)) (b i) (b j)
    refine (bottle_tri d _ (r (b i)) _).trans (max_le ?_ ?_)
    · exact (bottle_edge (nn _ _)).trans ((z _).trans_le pos)
    refine (bottle_tri d _ (r (b j)) _).trans (max_le (bott_map r short _ _) ?_)
    exact (bottle_edge (nn _ _)).trans ((v _).trans_le pos)

theorem via (r : Label B → Label D)
    (short : ∀ i j, labelDist D (dev p) (r i) (r j) ≤ labelDist B (dev p) i j)
    (same : ∀ i, a i = r (b i)) : Tracks D B p a b := by
  constructor
  · intro i j;rw [same i,same j];exact short _ _
  · intro i j;rw [same i,same j];exact bott_map r short _ _

theorem cover (h : Covers D B) (g : Solid B (dev p))
    (same : ∀ i, (a i).val = (b i).val) : Tracks D B p a b :=
  via (fun x => ⟨x.val,h.vert x.property⟩)
    (fun i j => (h.short (f:=id) (g (asPoint B i) (asPoint B j))).2)
    (fun i => Subtype.ext (same i))

theorem thread (w : Thread D B p) (a : Option M → Label D) :
    Tracks D B p a (rename w.same.boundary.same ∘ a) := by
  refine via (a:=a) (b:=rename w.same.boundary.same ∘ a) (rename w.same.boundary.same.symm) ?_ (fun _ => rfl)
  intro i j
  exact (w.same.metric rail_id (rename w.same.boundary.same.symm i)
    (rename w.same.boundary.same.symm j)).ge

end Tracks
end Oct.Marked
