import OctLatticeAtlas
import OctLatticeAffine
import OctLatticeFluxRim

/-!
Coherent frame corrections to the canonical parabola model.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset

namespace Wind

variable {V : Type} [DecidableEq V] {D : Complex V}
    {p q : V → Vec} {i j k : V}

def Fitted (p q : V → Vec) (a : Finset V) (ρ : Map) : Prop :=
  ∀ i ∈ a, ∀ j ∈ a, ρ.f (p j-p i) = q j-q i

theorem triangle_map (hp : 0 < det (p j-p i) (p k-p i))
    (hq : 0 < det (q j-q i) (q k-q i)) :
    Fitted p q {i,j,k} (affine hp hq) := by
  have base (x : V) (hx : x ∈ ({i,j,k} : Finset V)) :
      remap (p j-p i) (p k-p i) (q j-q i) (q k-q i) (p x-p i) = q x-q i := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · simp [remap,det]
    · exact remap_left hp _ _
    · exact remap_right hp _ _
  intro a ha b hb
  rw [← sub_sub_sub_cancel_right (p b) (p a) (p i),
    ← sub_sub_sub_cancel_right (q b) (q a) (q i)]
  exact (remap_sub _ _ _ _ _ _).trans (congrArg₂ (· - ·) (base b hb) (base a ha))


def Linear (F : Map) : Prop :=
   (∀ x y : Vec, F.f (x+y) = F.f x + F.f y) ∧
   (∀ (c : ℝ) (x : Vec), F.f (c • x) = c • F.f x)

theorem affine_linear {a b c d : Vec} (h : 0 < det a b) (k : 0 < det c d) :
    Linear (affine h k) := by
  constructor
  · intro x y
    apply Prod.ext <;> simp [affine,remap,det] <;> ring
  · intro s x
    apply Prod.ext <;> simp [affine,remap,det] <;> ring

structure Gauge (D : Complex V) (p q : V → Vec) where
  chart : Finset V → Map
  shift : Finset V → ℤ
  fit : ∀ a ∈ D, Fitted p q a (chart a)
  linear : ∀ a, Linear (chart a)
  meet : Aligned D p chart shift

theorem gauge {p : V → Plane} (L : Listing D)
    (d : Polygon D) (reg : Regular D p) (o : L.Forward p) :
    Nonempty (Gauge D (fun i => (p i).pt) (fun i => mark (L.index i))) := by
  have frames (a : Finset V) :
      ∃ f : Map, Linear f ∧ (a ∈ D → Fitted (fun i => (p i).pt) (fun i => mark (L.index i)) a f) := by
    by_cases ha : a ∈ D
    · obtain ⟨i,j,k,_,_,_,rfl⟩ := card_eq_three.mp (reg.size _ ha)
      rcases reg.choose_order ha with h|h
      · exact ⟨_,affine_linear _ _,fun _ => triangle_map (p:=fun i => (p i).pt) (q:=fun i => mark (L.index i))
        (i:=i) (j:=j) (k:=k) h.2 (ccw_of_around (Flux.ccw L d reg o h))⟩
      rw [insert_comm]
      exact ⟨_,affine_linear _ _,fun _ => triangle_map (p:=fun i => (p i).pt) (q:=fun i => mark (L.index i))
        (i:=j) (j:=i) (k:=k) h.2 (ccw_of_around (Flux.ccw L d reg o h))⟩
    exact ⟨⟨id,fun _ => rfl,fun _ _ => Iff.rfl⟩,⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun h => (ha h).elim⟩
  choose f fl hf using frames
  obtain ⟨α,g⟩ := align d (fun i => (p i).pt) f
  exact ⟨f,α,hf,fl,g⟩

end Wind

end
end Oct.Lattice
