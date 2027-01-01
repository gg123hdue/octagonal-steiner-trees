import BridgeWalk
/- From true costs on both sides of each edge to all scalar tests.
   No bundle below depends on any height or size of a search table. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}


variable {k : Nat}

/-- The two actual units of the reduction. No interval acceptance
predicate is part of this record. -/
structure Parameters (r s t : R) (k : Nat) : Prop where
  square : r*r=2
  positive : 0≤r
  bound : k<8
  phase : if k<4 then s=0 else 0<s ∧ s≤1
  force : 3-2*r ≤ t ∧ t≤r-1

theorem Parameters.seeds (w : Parameters r s t k) (i : Nat) :
    fits r s t (seedCell k i) := by
  have h := w.phase
  have e := w.force
  unfold fits
  simp only [seedCell,Span.accepts,arg,last]
  split at h
  next p => simp only [p,ite_true,form,eval,value]; grind
  next p => simp only [p,ite_false,form,eval,value]; grind

theorem weak_ok {a : F} (ha : 0≤eval r s a) : Atom.holds r s (weak a) :=
  ⟨ha,by simp [weak]⟩
theorem strong_ok {a : F} (ha : 0<eval r s a) : Atom.holds r s (strong a) :=
  ⟨by change 0≤eval r s a; grind, fun _ => ha⟩
theorem realizes_nil (r s : R) : Realizes r s [] := by
  intro _ h; contradiction
theorem realizes_cons {a : Atom} {xs : List Atom}
    (h : Atom.holds r s a) (p : Realizes r s xs) : Realizes r s (a::xs) := by
  intro v hv
  rcases List.mem_cons.mp hv with h'|h'
  · exact h' ▸ h
  · exact p v h'
theorem Parameters.phased (w : Parameters r s t k) : Realizes r s (sPhase k) := by
  have q := w.phase
  unfold sPhase
  split
  · exact realizes_nil r s
  next h =>
    simp only [h,ite_false] at q
    apply realizes_cons _ (realizes_nil r s)
    apply strong_ok
    simp only [arg,form,eval,value];grind

/-- A physical cut is specified by a component together with the length
of the removed arm. Descending replaces that length by the true norm of
the next segment. -/
inductive Cut (f : Frame r s k) : Tree R → R → Tree R → R → Prop where
  | root (x : Tree R) (d : R) : Cut f x d x d
  | left {h : Nat} {z : Pt R} {a b : R} {l u x : Tree R} {d e : R}
      (q : Cut f l (oct r ((l.root f).minus z)) x e) :
      Cut f (.joint h z a b l u) d x e
  | right {h : Nat} {z : Pt R} {a b : R} {l u x : Tree R} {d e : R}
      (q : Cut f u (oct r ((u.root f).minus z)) x e) :
      Cut f (.joint h z a b l u) d x e

def Lower (f : Frame r s k) (m : Nat) (total : R) (x : Tree R) (d : R) :=
  ∀ y e, Cut f x d y e →
    ((y.count:R)-1)*(28+4*r) ≤ Tree.paid r (y.rods f) ∧
    ((m:R)-(y.count:R)-1)*(28+4*r) ≤ total - Tree.paid r (y.rods f) - e

structure Placed (f : Frame r s k) (pos : Bool) (x : Tree R) (b : Branch) : Prop where
  colour : b.col=x.col
  root : ev r s b.top = (x.root f).localize pos (f.atIdx x.start)
  rim : b.rim=x.itinerary pos

theorem Placed.size {f : Frame r s k} {pos : Bool} {x : Tree R} {b : Branch}
    (h : Placed f pos x b) : b.rim.dirs.length=x.count := by
  rw [h.rim,Tree.itinerary,Tree.heads_count]

theorem Placed.mark (f : Frame r s k) (h : Nat) (v : Idx) (pos : Bool) :
    Placed f pos (.mark h v) (single h) := by
  constructor
  · rfl
  · change ev r s ptZero = (f.atIdx v).localize pos (f.atIdx v)
    rw [ev_zero]
    cases pos <;> apply Pt.eq <;> simp [origin,Pt.localize,Pt.face,Pt.minus,Pt.rev] <;> grind
  · cases pos <;> simp [Tree.itinerary,Tree.start,Tree.finish,Tree.heads,Tree.steps,
      Tree.turns,Tree.enter,Tree.leave,delta,Idx.sub,single]

def Budget (r : R) (m : Nat) (S : R) : Prop := S ≤ ((m:R)-1)*(28+4*r)
theorem physical_bounds {f : Frame r s k} {m : Nat} {pos : Bool} {x : Tree R} {S d : R}
    (ok : Budget r m S) (q : x.Pure f pos) (subtree : Lower f m S x d) :
    d ≤ (x.count:R)*(28+4*r)-x.rawCost r ∧
    (x.count:R)*(28+4*r)-x.rawCost r ≤ 28+4*r := by
  obtain ⟨l,u⟩ := subtree x d (.root x d)
  rw [q.amount] at l u
  unfold Budget at ok
  constructor <;> grind

theorem remaining {f : Frame r s k} {m : Nat} {pos : Bool} {x : Tree R}
    {b : Branch} {S d : R}
    (ok : Budget r m S) (q : x.Pure f pos) (subtree : Lower f m S x d)
    (loc : Placed f pos x b) (ready : Build r s t k b (x.rawCost r)) :
    d≤eval r s b.credit ∧ eval r s b.credit ≤ 28+4*r := by
  have h := (conserved ready).2
  rw [loc.size] at h
  obtain ⟨a,b⟩ := physical_bounds ok q subtree
  grind

end Oct.Bridge
