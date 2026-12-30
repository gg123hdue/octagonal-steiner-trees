import Measured
open Std Lean.Grind
set_option autoImplicit false
namespace Disk
open Lean.Grind.OrderedRing
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

def sqrtForce := Q.mk (-4) 3
def sample (u : Q) (f : F) := f.a.add (f.b.mul u)
def reads (u : Q) (x : Atom) :=
  (sample u x.f).nonneg && (!x.strict || (sample u x.f).apart)
def realizable (u : Q) (rows : List Atom) := rows.all (reads u)
def unitQ := Q.mk 1 0
theorem sample_eval (hr : r*r=2) (u : Q) (f : F) :
    eval r (value r u) f = value r (sample u f) := by
  have ha : ∀ x y : Q, value r (x.add y) = value r x + value r y := by
    intro x y
    simp only [value,Q.add]
    grind
  rw [sample,ha,eval_mul r hr]
  rfl
theorem realizable_sound (hr : r*r=2) (hp : 0≤r) {u : Q} {rows : List Atom}
    (h : realizable u rows = true) : Realizes r (value r u) rows := by
  intro x mem
  have a := List.all_eq_true.mp h x mem
  simp only [reads,Bool.and_eq_true,Bool.or_eq_true] at a
  have b := sign_correct r hr hp _ a.1
  simp only [Atom.holds,sample_eval hr]
  refine ⟨b,?_⟩
  intro he
  rcases a.2 with j|j
  · simp [he] at j
  · have ne := value_ne r hr _ j
    grind

def achievable (rows : List Atom) := realizable unitQ rows
theorem unit_sound (hr : r*r=2) (hp : 0≤r) {rows : List Atom}
    (h : achievable rows = true) : Realizes r 1 rows := by
  have x : value r unitQ = 1 := by simp only [unitQ,value]; grind
  rw [←x]
  exact realizable_sound hr hp h
theorem span_reads {a : Span} {s : R} (h : Realizes r s a.rows) : a.accepts r s := by
  have p : 0 ≤ eval r s a.lo := (h (weak a.lo) (by simp [Span.rows])).1
  have q : 0 ≤ eval r s a.hi.neg := (h (weak a.hi.neg) (by simp [Span.rows])).1
  rw [eval_opposite] at q
  exact ⟨p,by grind⟩

def Spec.data (k : Nat) : Spec → Branch
  | tip i => single i
  | merge e a b => (fork k (a.data k) (b.data k) e).out
def Spec.good (k : Nat) : Spec → Bool
  | tip i =>
    decide (i<3) && achievable (seedCell k i).sh.rows &&
      realizable sqrtForce (seedCell k i).ft.rows
  | merge e a b =>
    a.good k && b.good k && validPair (a.data k).col (b.data k).col && decide (e<6) &&
    achievable (fork k (a.data k) (b.data k) e).tests &&
      (demandTests k (fork k (a.data k) (b.data k) e).out.rim).any
        (realizable sqrtForce)
theorem construct {k : Nat} (hr : r*r=2) (hp : 0≤r) {a : Spec} (h : a.good k = true) :
    ∃ u, Build r 1 (value r sqrtForce) k (a.data k) u := by
  induction a with
  | tip i =>
    simp only [Spec.good,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨0,.leaf i h.1.1 ⟨span_reads (unit_sound hr hp h.1.2),
      span_reads (realizable_sound hr hp h.2)⟩⟩
  | merge e a b ha hb =>
    simp only [Spec.good,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨p,q⟩,v⟩,step⟩,costs⟩,w⟩ := h
    obtain ⟨u,U⟩ := ha p
    obtain ⟨z,Z⟩ := hb q
    obtain ⟨f,m,ok⟩ := List.any_eq_true.mp w
    exact ⟨_,.node e U Z v step (unit_sound hr hp costs) ⟨_,m,realizable_sound hr hp ok⟩⟩


def isExample (k : Nat) (a b : Spec) (e : Nat) :=
  let x := a.data k
  let y := b.data k
  a.good k && b.good k && achievable (sPhase k) &&
  Eligible x y && decide (e<6) && returns x y e &&
  achievable (admissibleBar (bridge k x y e)) &&
  decide (Pattern k x y e) && decide (sample unitQ (bridge k x y e).gain = ⟨0,0⟩)

theorem example_ok {k e : Nat} (hr : r*r=2) (hp : 0≤r)
    (a b : Spec) (h : isExample k a b e = true) :
    ∃ x y u v, Diagram r 1 (3*r-4) k x y e u v ∧ Pattern k x y e ∧
      buildCost r 1 k x y e u v = allowance r x y := by
  simp only [isExample,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨pa,pb⟩,ph⟩,el⟩,step⟩,arc⟩,bar⟩,pat⟩,gain⟩ := h
  obtain ⟨u,U⟩ := construct hr hp pa
  obtain ⟨v,V⟩ := construct hr hp pb
  have f : value r sqrtForce = 3*r-4 := by simp only [value,sqrtForce]; grind
  have D : Diagram r 1 (3*r-4) k (a.data k) (b.data k) e u v := by
    rw [←f]
    exact ⟨U,V,unit_sound hr hp ph,el,step,arc,unit_sound hr hp bar⟩
  refine ⟨_,_,_,_,D,pat,?_⟩
  have g := sample_eval hr unitQ (bridge k (a.data k) (b.data k) e).gain
  have c : value r unitQ = 1 := by simp only [unitQ,value]; grind
  rw [gain,c,accounting D] at g
  have z : value r ⟨0,0⟩ = 0 := by simp only [value]; grind
  rw [z] at g
  grind

theorem both_examples (hr : r*r=2) (hp : 0≤r) :
    (∃ x y u v, Diagram r 1 (3*r-4) 6 x y 0 u v ∧ Pattern 6 x y 0 ∧
      buildCost r 1 6 x y 0 u v = allowance r x y) ∧
    (∃ x y u v, Diagram r 1 (3*r-4) 7 x y 2 u v ∧ Pattern 7 x y 2 ∧
      buildCost r 1 7 x y 2 u v = allowance r x y) :=
  ⟨example_ok hr hp arm6 rest6 (by decide +kernel),
   example_ok hr hp arm7 rest7 (by decide +kernel)⟩
#print axioms Disk.both_examples

end Disk
