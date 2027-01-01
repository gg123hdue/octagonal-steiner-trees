import OctLatticeRoad
import OctLatticeTripods

/-!
No unlisted boundary mark is met on an arc. Visibility follows from the comparison polygon.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Wind hiding count
open Bridge.Rooted
namespace Developed

variable {V M J : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {U : Developed D p} {T : Topology M J} {lift : Node M J → Point D}
    {g : U.Lens}

theorem universal_high (U : Developed D p) (k : ℕ) (x : Point D)
    (h : ∀ i, x = asPoint D i → U.listing.index i.val ≠ k) : high k (U.output x) := by
  by_cases ex : ∃ i : Label D, U.listing.index i.val = k
  · obtain ⟨i,rfl⟩ := ex
    exact U.output_high (i:=i) (fun e => h i e rfl)
  have pos (j : V) (m : j ∈ vertices D) :
      0 < det (tangent k) (mark (U.listing.index j)-mark k) :=
    above (fun e => ex ⟨⟨j,m⟩,e.symm⟩)
  have nz : ∃ j ∈ vertices D, 0 < x.val j := by
    by_contra! bad
    have n := Finset.sum_nonpos bad
    linarith [(simplex_point x).2.2]
  obtain ⟨i,m,e⟩ := nz
  rw [high,output,Wind.compare,project_det _ _ _ (simplex_point x)]
  exact Finset.sum_pos' (fun j h => mul_nonneg ((simplex_point x).1 _) (pos j h).le)
    ⟨i,m,mul_pos e (pos i m)⟩

theorem internal {rule : Rule M J} {e f : M ⊕ J}
    {i j : Node M J} {n : ℕ} {l : List (Node M J)} (h : Road T rule i e f j n l) :
    ∀ w ∈ l, ∃ k, w = joint k := by
  induction h with
  | one => simp
  | @cons _ _ _ _ _ j _ _ _ _ _ _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with h|h
    · exact ⟨j,h⟩
    exact ih _ h

theorem leaf_joint (a : Option M) (j : J) : leaf a ≠ joint j := by
  cases a <;> simp [leaf,joint]

theorem leaf_eq {a b : Option M} (h : (leaf a : Node M J) = leaf b) : a=b := by
  cases a <;> cases b <;> simp [leaf] at h ⊢
  exact h

namespace Drawing
variable (W : Drawing g T lift) {N K : List (Node M J)} {a : Option M} {i : Node M J}

theorem land_meet {x y : Point D} (P : U.Route (lift i) x) (Q : U.Route (lift i) y)
    (p : P.Covered (W.land N)) (q : Q.Covered (W.land K))
    (h : ∀ z ∈ N, z ∈ K → z=i) :
    ∀ z, points P.all z → points Q.all z → z=U.output (lift i) := by
  intro z u v
  obtain ⟨x,hx,e⟩ := p z u
  obtain ⟨y,hy,f⟩ := q z v
  obtain rfl := U.output_injective W.polygon (e.trans f.symm)
  rw [← e,W.intersection h hx hy]

theorem label_in {x : Point D} {k : Label D}
    (hx : x ∈ W.land N) (eq : x = asPoint D k) : leaf (W.home.symm k) ∈ N :=
  W.node (by rw [W.labels,W.home.apply_symm_apply,← eq];exact hx)

theorem from_root {e f : M ⊕ J} {rule : Rule M J} {n : ℕ} {j : J}
    {l : List (Node M J)}
    (path : Road T rule (joint j) e f (leaf a) n l) :
    ∀ i, leaf i ∈ (joint j::l)++[leaf a] → i = a := by
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · rcases List.mem_cons.mp h with h|h
    · exact (leaf_joint i j h).elim
    obtain ⟨k,g⟩ := internal path _ h
    exact (leaf_joint i k g).elim
  exact leaf_eq (List.mem_singleton.mp h)

theorem away_from {x y : Point D} (P : U.Route x y)
    (m : P.Covered (W.land N)) (h : ∀ i, leaf i ∈ N → i = a)
    {k : ℕ} (ne : k ≠ serial U W.home a) {z : Vec}
    (e : points P.all z) : high k z := by
  obtain ⟨x,hx,rfl⟩ := m _ e
  apply U.universal_high
  intro i eq hi
  have f := h _ (W.label_in hx eq)
  apply ne
  rw [serial,← f,W.home.apply_symm_apply,hi]

def branch (P : U.Route (lift i) (lift (leaf a))) :
    Wind.Branch (U.output (lift i)) (mark (serial U W.home a)) where
  next := U.output P.next
  tail := P.tail
  path := by
    have e := P.chain
    have q : U.output (lift (leaf a)) = mark (serial U W.home a) := by
      rw [W.labels,U.output_mark];rfl
    rw [q] at e
    exact e

theorem inward (P : U.Route (lift i) (lift (leaf a)))
    (m : P.Covered (W.land N)) (h : ∀ b, leaf b ∈ N → b = a) :
    Inward (serial U W.home a) (W.branch P) := by
  intro k ne e he
  have m (z : Vec) := W.away_from P m h ne (z:=z)
  exact ⟨m _ ⟨e,he,left_mem_segment _ _ _⟩,m _ ⟨e,he,right_mem_segment _ _ _⟩⟩


theorem visibility {x y : Point D} (P : U.Route x y) (m : P.Covered (W.land N))
    {E : List Wind.Edge} (sub : ∀ z, points E z → points P.all z)
    (avoid : ¬points E (U.output (lift (leaf a)))) :
    Visible (U.output (lift (leaf a))) E := by
  refine ⟨tangent (serial U W.home a),?_⟩
  have h (v : Vec) (hv : points E v) :
      0 < det (tangent (serial U W.home a)) (v-U.output (lift (leaf a))) := by
    obtain ⟨z,_,rfl⟩ := m _ (sub v hv)
    rw [W.labels,U.output_mark]
    apply U.output_high (i:=W.home a)
    intro e
    apply avoid
    rw [W.labels,← e]; exact hv
  intro e he
  exact ⟨h _ ⟨e,he,left_mem_segment _ _ _⟩,h _ ⟨e,he,right_mem_segment _ _ _⟩⟩

end Drawing
end Developed

end
end Oct.Lattice
