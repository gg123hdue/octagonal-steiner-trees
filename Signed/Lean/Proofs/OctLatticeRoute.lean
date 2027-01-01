import OctLatticeSeam
import OctLatticeConcatenate

/-!
Simple routes of actual lifted pieces, with explicit endpoints, supports and angular accounting.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Wind hiding count
namespace Developed
variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}
    (U : Developed D p)

structure Leg (x y : Point D) (r : Ray V) : Prop where
  face : r.face ∈ D
  enter : x.val ∈ simplex r.face
  leave : y.val ∈ simplex r.face
  nonzero : r.v ≠ 0
  forward : ∃ l : ℝ, 0 < l ∧ U.dev y - U.dev x = l • r.v

structure Route (a b : Point D) where
  next : Point D
  prev : Point D
  first : Ray V
  last : Ray V
  x : U.Leg a next first
  y : U.Leg prev b last
  tail : List Wind.Edge
  lead : List Wind.Edge
  pieces : (U.output a,U.output next)::tail = lead++[(U.output prev,U.output b)]
  chain : Wind.Chain (U.output next) (U.output b) tail
  initial : ¬ points tail (U.output a)
  final : ¬ points lead (U.output b)
  ne : U.output a ≠ U.output b

variable {U} {a b c x y : Point D} {r s : Ray V}

theorem Leg.ne (h : U.Leg x y r) : x ≠ y := by
  obtain ⟨l,hl,e⟩ := h.forward
  intro he
  rw [he,sub_self] at e
  exact (smul_ne_zero hl.ne' h.nonzero) e.symm

theorem Leg.reverse (h : U.Leg x y r) : U.Leg y x r.rev := by
  obtain ⟨l,hl,e⟩ := h.forward
  refine ⟨h.face,h.leave,h.enter,neg_ne_zero.mpr h.nonzero,l,hl,?_⟩
  rw [← neg_sub (U.dev y) (U.dev x),e,Ray.rev]
  simp

theorem Leg.along (h : U.Leg x y r) (g : U.Lens) :
    Wind.Along (U.output y - U.output x) (g.out r) := by
  obtain ⟨l,hl,e⟩ := h.forward
  exact ⟨l,hl,U.map_direction g (a:=⟨_,h.face⟩) h.enter h.leave e⟩

theorem Leg.step (h : U.Leg x y r) (k : U.Leg y c s)
    (free : FreePoint y) (turn : OpenTurn r.v s.v) :
    Wind.Step D U.source r.face r.v s.face s.v := by
  obtain ⟨l,hl,u⟩ := h.forward
  obtain ⟨m,hm,v⟩ := k.forward
  exact U.seam_turn (a:=⟨_,h.face⟩) (b:=⟨_,k.face⟩) h.enter h.leave k.enter k.leave
    free hl hm u v turn

namespace Route
variable (P : U.Route a b) (Q : U.Route b c)

def all := (U.output a,U.output P.next)::P.tail

def Meets := ∀ z, points P.all z → points Q.all z → z = U.output b

def Covered (S : Set (Point D)) := ∀ z, points P.all z → ∃ x ∈ S, U.output x = z

def Turns (g : U.Lens) (n : ℕ) :=
  g.Trace (U.output a) (U.output b) (U.output P.next) P.first P.last n P.tail P.lead

theorem full : Wind.Chain (U.output a) (U.output b) P.all := .cons P.chain

theorem end_split : P.all = P.lead++[(U.output P.prev,U.output b)] := P.pieces

theorem left : points P.all (U.output a) :=
  points_cons.mpr (.inl (left_mem_segment _ _ _))

theorem right : points P.all (U.output b) := by
  rw [P.end_split]
  exact points_append.mpr (.inr (points_cons.mpr (.inl (right_mem_segment _ _ _))))

theorem tail_sub {v : Vec} (u : points P.tail v) : points P.all v :=
  points_cons.mpr (.inr u)

theorem lead_sub {v : Vec} (u : points P.lead v) : points P.all v := by
  rw [P.end_split]; exact points_append.mpr (.inl u)

def single (d : Polygon D) (h : U.Leg a b r) : U.Route a b where
  next := b
  prev := a
  first := r
  last := r
  x := h
  y := h
  tail := []
  lead := []
  pieces := rfl
  chain := .nil _
  initial := by simp [points]
  final := by simp [points]
  ne := fun e => h.ne (U.output_injective d e)

theorem single_turns (d : Polygon D) (h : U.Leg a b r) (g : U.Lens) :
    (single d h).Turns g 0 :=
  .tip (single d h).ne (h.along g)

def join (meet : P.Meets Q) : U.Route a c where
  next := P.next
  prev := Q.prev
  first := P.first
  last := Q.last
  x := P.x
  y := Q.y
  tail := P.tail ++ Q.all
  lead := P.all ++ Q.lead
  pieces := by
    rw [← List.cons_append,Q.end_split,List.append_assoc]
    rfl
  chain := P.chain.append Q.full
  initial := by
    intro h
    rcases points_append.mp h with u|u
    · exact P.initial u
    exact P.ne (meet _ P.left u)
  final := by
    intro h
    rcases points_append.mp h with u|u
    · exact Q.ne (meet _ u Q.right).symm
    exact Q.final u
  ne := by
    intro eq
    exact P.ne (meet _ P.left (by rw [eq]; exact Q.right))

theorem join_all (meet : P.Meets Q) : (P.join Q meet).all = P.all ++ Q.all := rfl

theorem join_turns {m n k : ℕ} {g : U.Lens} (meet : P.Meets Q)
    (free : FreePoint b) (p : P.Turns g m) (q : Q.Turns g n)
    (bend : Gauge.Bend P.last.v Q.first.v k) :
    (P.join Q meet).Turns g (m+k+n) := by
  have front : DisjointArc P.lead Q.all := by
    apply clear
    intro z h l
    exact P.final ((meet z (P.lead_sub h) l) ▸ h)
  have back : DisjointArc P.all Q.tail := by
    apply clear
    intro z h l
    exact Q.initial ((meet z h (Q.tail_sub l)) ▸ l)
  exact Gauge.Trace.append p q (P.y.step Q.x free bend.openTurn) bend front back

theorem join_covered {S T R : Set (Point D)}
    (meet : P.Meets Q) (left : P.Covered S) (right : Q.Covered T)
    (h : S ⊆ R) (k : T ⊆ R) : (P.join Q meet).Covered R := by
  intro z hz
  rw [join_all] at hz
  rcases points_append.mp hz with u|u
  · obtain ⟨x,hx,e⟩ := left z u
    exact ⟨x,h hx,e⟩
  obtain ⟨x,hx,e⟩ := right z u
  exact ⟨x,k hx,e⟩

theorem join_at {S T : Set (Point D)} (d : Polygon D) (left : P.Covered S)
    (right : Q.Covered T) (h : ∀ x ∈ S, x ∈ T → x = b) : P.Meets Q := by
  intro z u v
  obtain ⟨x,hx,e⟩ := left z u
  obtain ⟨y,hy,f⟩ := right z v
  obtain rfl := U.output_injective d (e.trans f.symm)
  rw [← e,h x hx hy]

end Route
end Developed

end
end Oct.Lattice
