import ContactFrame
/- Exact projection of the local demand tests on the two cost-minimizing
   patterns. Missing pressure information survives even at equality. -/
open Std Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Disk.Band
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s t t₀ u v : R} {k e : Nat} {x y : Branch}

/-- Reflected intervals [1/5, r-1] and [3-2r, 9/5-r].
    Division by 5 is not assumed in the base ring. -/
def interval (r t : R) (k : Nat) : Prop :=
  if k=6 then 1≤5*t ∧ t≤r-1 else 3-2*r≤t ∧ 5*t≤9-5*r

def band (k : Nat) :=
  if k=6 then [weak (form (-1) 0 5 0), weak (form (-1) 1 (-1) 0)]
  else [weak (form (-3) 2 1 0), weak (form 9 (-5) (-5) 0)]

theorem interval_iff :
    interval r t k ↔ Realizes r t (band k) := by
  unfold interval band
  split <;> simp only [Realizes,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,Atom.holds,eval,weak,value,form] <;> grind

/-- Each check asks for an identical row or a pair of opposite bounds
    contradicting the strict negation. The bounds at positions 1 and 2
    come from the seed interval in the reverse implication. -/
def imply (rows targets : List Atom) : Bool :=
  targets.all fun a => !a.strict &&
    ([0,1] ++ (List.range rows.length).flatMap (fun i => [257+i,512+256*i])).any
      (derives rows a.f)

theorem sound (hr : r*r=2) (hp : 0≤r) {xs ys : List Atom}
    (ok : imply xs ys = true) (h : Realizes r t xs) : Realizes r t ys := by
  intro a ha
  have row := List.all_eq_true.mp ok a ha
  simp only [Bool.and_eq_true] at row
  obtain ⟨i,_,w⟩ := List.any_eq_true.mp row.2
  refine ⟨derives_sound hr hp w h, ?_⟩
  intro strict
  have l := row.1
  rw [strict] at l
  contradiction

def certify (k : Nat) : Spec → Bool
  | .tip i => imply (band k) (seedCell k i).ft.rows
  | .merge e a b => certify k a && certify k b &&
    (demandTests k (fork k (a.data k) (b.data k) e).out.rim).any (imply (band k))

theorem new_t (hr : r*r=2) (hp : 0≤r) (within : interval r t k)
    (old : Build r s t₀ k x u) (ok : certify k x.spec = true) :
    Build r s t k x u := by
  have ht := interval_iff.mp within
  induction old with
  | leaf i hi f =>
    change imply (band _) (seedCell _ i).ft.rows = true at ok
    exact .leaf i hi ⟨f.1, span_reads (sound hr hp ok ht)⟩
  | @node a b u v e l m orient step costs weights il im =>
    change certify k (.merge e a.spec b.spec) = true at ok
    rw [certify, data_of_build l, data_of_build m] at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨w,hw,ok'⟩ := List.any_eq_true.mp ok.2
    exact .node e (il ok.1.1) (im ok.1.2) orient step costs
      ⟨w,hw,sound hr hp ok' ht⟩

def seed (k : Nat) := (seedCell k 0).ft.rows

theorem inherited (h : Build r s t k x u) : Realizes r t (seed k) := by
  induction h with
  | leaf i hi f => exact Span.gives f.2
  | node _ _ _ _ _ _ _ il _ => exact il

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem top (h : Build r s t k x u) (n : x.rim.dirs.length=4) :
    HasForces r t k x.rim := by
  cases h with
  | leaf => simp [single] at n
  | node _ _ _ _ _ _ w => exact w

def upperTest (k : Nat) (b : Branch) :=
  (demandTests k b.rim).all (fun xs => imply (seed k ++ xs) (band k))

theorem tests (d : Diagram r s t k x y e u v) (p : Pattern k x y e) :
    certify k x.spec = true ∧ certify k y.spec = true ∧ upperTest k y = true := by
  have hz := data_of_build d.2.1
  rcases p.1 with ⟨rfl,rfl,l,m⟩|⟨rfl,rfl,l,m⟩ <;>
    rw [m] at hz <;> rw [l,m,←hz] <;> decide +kernel

theorem necessary (hr : r*r=2) (hp : 0≤r)
    (d : Diagram r s t k x y e u v) (p : Pattern k x y e) : interval r t k := by
  obtain ⟨w,hw,ok⟩ := top d.2.1 p.2.2.1
  have cert := List.all_eq_true.mp (tests d p).2.2 w hw
  exact interval_iff.mpr (sound hr hp cert (combine (inherited d.2.1) ok))

theorem exact_range (hr : r*r=2) (hp : 0≤r)
    (d : Diagram r s t₀ k x y e u v) (p : Pattern k x y e) :
    Diagram r s t k x y e u v ↔ interval r t k := by
  refine ⟨fun h => necessary hr hp h p,?_⟩
  intro ht
  obtain ⟨a,b,_⟩ := tests d p
  exact ⟨new_t hr hp ht d.1 a, new_t hr hp ht d.2.1 b, d.2.2⟩

#print axioms Disk.Band.exact_range
end Disk.Band
