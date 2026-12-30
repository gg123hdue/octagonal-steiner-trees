import Gap
open Std Lean.Grind
namespace Four
namespace Lattice
open Lean.Grind.OrderedRing
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]


abbrev Vec := Seven Int

def iSeven (z : Vec) : Seven R :=
  ⟨z.a,z.b,z.c,z.d,z.e,z.f,z.g⟩

def prefixes (z : Vec) : Seven R :=
  let y := iSeven (R:=R) z
  ⟨y.a,y.a+y.b,y.a+y.b+y.c,y.a+y.b+y.c+y.d,y.a+y.b+y.c+y.d+y.e,
    y.a+y.b+y.c+y.d+y.e+y.f,y.a+y.b+y.c+y.d+y.e+y.f+y.g⟩

def tailSums (x : Seven Q) : Seven Q :=
  let f := plus x.f x.g
  let e := plus x.e f
  let d := plus x.d e
  let c := plus x.c d
  let b := plus x.b c
  ⟨plus x.a b,b,c,d,e,f,x.g⟩

theorem summation (r : R) (x : Seven Q) (z : Vec) :
    face8 r x (prefixes z) = scal (spell r (tailSums x)) (iSeven z) := by
  simp only [face8, scal, prefixes, tailSums, spell, add_value]
  grind

def upperDiff (m a : Int) (g h : Q) : Q :=
  ⟨328440*m*a - 10000000*(g.a-h.a), -10000000*(g.b-h.b)⟩

theorem upperDiff_value (r : R) (m a : Int) (g h : Q) :
    value r (upperDiff m a g h) =
    328440*(m:R)*(a:R)-10000000*(value r g-value r h) := by
  simp only [upperDiff,value]
  grind

def approxTest (m : Int) (a : Vec) (g h : Seven Q) : Bool :=
  nonneg (upperDiff m a.a g.a h.a) &&
  nonneg (upperDiff m a.b g.b h.b) &&
  nonneg (upperDiff m a.c g.c h.c) &&
  nonneg (upperDiff m a.d g.d h.d) &&
  nonneg (upperDiff m a.e g.e h.e) &&
  nonneg (upperDiff m a.f g.f h.f) &&
  nonneg (upperDiff m a.g g.g h.g)
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem comparison_row (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (m a z : Int) (g h : Q) (hz : 0 ≤ z) (ok : nonneg (upperDiff m a g h) = true) :
    0 ≤ (328440*(m:R)*(a:R)-10000000*(value r g-value r h))*(z:R) := by
  rw [← upperDiff_value]
  exact mul_nonneg (sign_correct r hr hp _ ok) (nonneg_intCast_of_nonneg _ hz)

theorem approx_sound (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (m : Int) (a z : Vec) (g h : Seven Q) (hm : 0 < m) (hz : Weak z)
    (h₁ : face8 r h (prefixes z) < face8 r g (prefixes z))
    (ok : approxTest m a (tailSums g) (tailSums h) = true) :
    1 ≤ scal a z := by
  rw [summation, summation] at h₁
  simp only [approxTest, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨a0,b⟩,c⟩,d⟩,e⟩,f⟩,g0⟩ := ok
  obtain ⟨A,B,C,D,E,F,G⟩ := hz
  have ha := comparison_row r hr hp _ _ _ _ _ A a0
  have hb := comparison_row r hr hp _ _ _ _ _ B b
  have hc := comparison_row r hr hp _ _ _ _ _ C c
  have hd := comparison_row r hr hp _ _ _ _ _ D d
  have he := comparison_row r hr hp _ _ _ _ _ E e
  have hf := comparison_row r hr hp _ _ _ _ _ F f
  have hg := comparison_row r hr hp _ _ _ _ _ G g0
  apply Classical.byContradiction
  intro hn
  have hmi := nonneg_intCast_of_nonneg (R:=R) m (by omega)
  have hneg := nonneg_intCast_of_nonneg (R:=R) (-scal a z) (by omega)
  have hbad := mul_nonneg hmi hneg
  simp only [scal,iSeven,spell] at h₁ hbad
  grind

end Lattice

end Four
