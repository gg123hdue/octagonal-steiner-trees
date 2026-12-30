/- Exact arithmetic for eight-site profiles. -/
import Std

namespace Four

structure Q where
  a : Int
  b : Int
  deriving Repr

def plus (x y : Q) : Q := ⟨x.a+y.a, x.b+y.b⟩
def minus (x y : Q) : Q := ⟨x.a-y.a, x.b-y.b⟩
def opp (x : Q) : Q := ⟨-x.a, -x.b⟩
def triple (x : Q) : Q := ⟨3*x.a, 3*x.b⟩
def mulQ (x : Q) : Q := ⟨2*x.b-x.a, x.a-x.b⟩
def nonneg (x : Q) : Bool :=
  if x.a ≥ 0 then x.b ≥ 0 || x.a*x.a ≥ 2*x.b*x.b
  else x.b ≥ 0 && 2*x.b*x.b ≥ x.a*x.a


def total (u v w : Q) : Q := plus (plus u v) w

end Four
