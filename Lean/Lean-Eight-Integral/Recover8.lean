import Cell40
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]


theorem rec_a (r : R) (hr : r*r=2) (x : Seven R) (s : R) :
    scal (spell r ⟨⟨-30415560,-21290892⟩,⟨-51271944,-36788344⟩,⟨90812172,64162348⟩,⟨-8255652,-5793440⟩,⟨-8255652,-6807292⟩,⟨-869016,-289672⟩,⟨-869016,-289672⟩⟩) (slack40 r x s) =
      328440 * 36209 * ((306+103*r)*x.a - 2*(12 + 4*r)*s) := by
  simp only [slack40, basePrice, addedPrice, face8, scal, spell, base8, extra8, value]
  grind


theorem rec_b (r : R) (hr : r*r=2) (x : Seven R) (s : R) :
    scal (spell r ⟨⟨28025766,17778619⟩,⟨-22449580,-16004378⟩,⟨10066102,7459054⟩,⟨-13469748,-9305713⟩,⟨-3620900,-1556987⟩,⟨-2172540,72418⟩,⟨-2172540,72418⟩⟩) (slack40 r x s) =
      328440 * 36209 * ((306+103*r)*x.b - 2*(30 - 1*r)*s) := by
  simp only [slack40, basePrice, addedPrice, face8, scal, spell, base8, extra8, value]
  grind


theorem rec_c (r : R) (hr : r*r=2) (x : Seven R) (s : R) :
    scal (spell r ⟨⟨14121510,8219443⟩,⟨58368908,41205842⟩,⟨-52503050,-37584942⟩,⟨-17235484,-11912761⟩,⟨651762,6046903⟩,⟨-2751884,72418⟩,⟨-2751884,72418⟩⟩) (slack40 r x s) =
      328440 * 36209 * ((306+103*r)*x.c - 2*(38 - 1*r)*s) := by
  simp only [slack40, basePrice, addedPrice, face8, scal, spell, base8, extra8, value]
  grind


theorem rec_d (r : R) (hr : r*r=2) (x : Seven R) (s : R) :
    scal (spell r ⟨⟨14121510,8219443⟩,⟨58368908,41205842⟩,⟨-52503050,-37584942⟩,⟨-17235484,-11912761⟩,⟨11731716,9776430⟩,⟨-2751884,72418⟩,⟨-2751884,72418⟩⟩) (slack40 r x s) =
      328440 * 36209 * ((306+103*r)*x.d - 2*(38 - 1*r)*s) := by
  simp only [slack40, basePrice, addedPrice, face8, scal, spell, base8, extra8, value]
  grind


theorem rec_e (r : R) (hr : r*r=2) (x : Seven R) (s : R) :
    scal (spell r ⟨⟨14121510,8219443⟩,⟨58368908,41205842⟩,⟨-52503050,-37584942⟩,⟨-17235484,-11912761⟩,⟨11731716,9776430⟩,⟨8328070,3801945⟩,⟨-2751884,72418⟩⟩) (slack40 r x s) =
      328440 * 36209 * ((306+103*r)*x.e - 2*(38 - 1*r)*s) := by
  simp only [slack40, basePrice, addedPrice, face8, scal, spell, base8, extra8, value]
  grind


theorem rec_f (r : R) (hr : r*r=2) (x : Seven R) (s : R) :
    scal (spell r ⟨⟨-16511304,-12745568⟩,⟨-51127108,-36788344⟩,⟨34326132,24404866⟩,⟨37440106,24984210⟩,⟨-9776430,-7350427⟩,⟨-4127826,144836⟩,⟨-4127826,144836⟩⟩) (slack40 r x s) =
      328440 * 36209 * ((306+103*r)*x.f - 2*(57 - 2*r)*s) := by
  simp only [slack40, basePrice, addedPrice, face8, scal, spell, base8, extra8, value]
  grind


theorem rec_g (r : R) (hr : r*r=2) (x : Seven R) (s : R) :
    scal (spell r ⟨⟨-16511304,-12745568⟩,⟨-51127108,-36788344⟩,⟨34326132,24404866⟩,⟨37440106,24984210⟩,⟨-9776430,-7350427⟩,⟨-4127826,144836⟩,⟨6952128,3874363⟩⟩) (slack40 r x s) =
      328440 * 36209 * ((306+103*r)*x.g - 2*(57 - 2*r)*s) := by
  simp only [slack40, basePrice, addedPrice, face8, scal, spell, base8, extra8, value]
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem slack_kernel (r : R) (hr : r*r=2) (x : Seven R) (s : R)
    (h : Vanish (slack40 r x s)) : PeakLine r x s := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  have ka := rec_a r hr x s
  simp only [scal, a,b,c,d,e,f,g] at ka
  have kb := rec_b r hr x s
  simp only [scal, a,b,c,d,e,f,g] at kb
  have kc := rec_c r hr x s
  simp only [scal, a,b,c,d,e,f,g] at kc
  have kd := rec_d r hr x s
  simp only [scal, a,b,c,d,e,f,g] at kd
  have ke := rec_e r hr x s
  simp only [scal, a,b,c,d,e,f,g] at ke
  have kf := rec_f r hr x s
  simp only [scal, a,b,c,d,e,f,g] at kf
  have kg := rec_g r hr x s
  simp only [scal, a,b,c,d,e,f,g] at kg
  unfold PeakLine
  dsimp only
  grind

end Four
