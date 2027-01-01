import BridgeLedger
/-! Price comparisons for moving a pair of attachment points. Edge lists may still contain loops of length zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked
open scoped Classical


variable {X : Type} {d : X → X → ℝ} {S : Finset X}
  {K : List (X × X)} {x y a b c : X}
def Patch (d : X → X → ℝ) (x a b c y : X) :=
  ∀ p q, d x a + d x y + d y b + d y c ≤
    d x p + d p a + d p q + d q b + d q c
namespace Least

/-- Resolve both old junctions by adding two new attachment sites. -/
theorem bridge (h : Least d S ((x,a)::(x,y)::(y,b)::K)) :
    Patch d x a b y y := by
  intro p q
  let L := (x,p)::(p,a)::(p,q)::(q,b)::(q,y)::K
  have net : Network S L := by
    intro s hs t ht P hp
    have xp : P x ↔ P p := hp (x,p) (by simp [L])
    have pa : P p ↔ P a := hp (p,a) (by simp [L])
    have pq : P p ↔ P q := hp (p,q) (by simp [L])
    have qb : P q ↔ P b := hp (q,b) (by simp [L])
    have qy : P q ↔ P y := hp (q,y) (by simp [L])
    apply h.covers s hs t ht P
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl|rfl|rfl|m
    · exact xp.trans pa
    · exact xp.trans (pq.trans qy)
    · exact qy.symm.trans qb
    · exact hp _ (by simp [L,m])
  have k := h.minimum.trans (steiner_le h.travel net)
  simp only [L,weight_cons] at k
  rw [h.travel.refl]
  linarith

/-- Move an entire trivalent neighbour. A loop at its old site has
no effect on the predicate characterizing connectivity. -/
theorem slide (h : Least d S ((x,a)::(x,y)::(y,b)::(y,c)::K))
    (xy : x ≠ y) (ay : a ≠ y) (by' : b ≠ y) (cy : c ≠ y) (free : y ∉ S)
    (tail : ∀ e ∈ K, inc y e → e.1=e.2) : Patch d x a b c y := by
  intro p q
  let L := (x,p)::(p,a)::(p,q)::(q,b)::(q,c)::K
  have net : Network S L := by
    intro s hs t ht P hp
    let Q (u : X) := if u=y then P q else P u
    have eq (u : X) (hu : u ≠ y) : Q u = P u := ite_eq_right hu
    have atY : Q y = P q := ite_eq_left rfl
    have xp : P x ↔ P p := hp (x,p) (by simp [L])
    have pa : P p ↔ P a := hp (p,a) (by simp [L])
    have pq : P p ↔ P q := hp (p,q) (by simp [L])
    have qb : P q ↔ P b := hp (q,b) (by simp [L])
    have qc : P q ↔ P c := hp (q,c) (by simp [L])
    rw [← eq s (fun e => free (e ▸ hs)),← eq t (fun e => free (e ▸ ht))]
    apply h.covers s hs t ht Q
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl|rfl|rfl|rfl|m
    · change Q x ↔ Q a
      rw [eq _ xy,eq _ ay]
      exact xp.trans pa
    · change Q x ↔ Q y
      rw [eq _ xy,atY]
      exact xp.trans pq
    · change Q y ↔ Q b
      rw [atY,eq _ by']
      exact qb
    · change Q y ↔ Q c
      rw [atY,eq _ cy]
      exact qc
    · by_cases hit : inc y e
      · rw [tail e m hit]
      rw [eq _ (fun a => hit (.inl a.symm)),eq _ (fun a => hit (.inr a.symm))]
      exact hp _ (by simp [L,m])
  have k := h.minimum.trans (steiner_le h.travel net)
  simp only [L,weight_cons] at k
  linarith

end Least

end Oct.Bridge.Rooted
