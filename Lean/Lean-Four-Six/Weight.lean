import Split
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem truncate (x y z a : R) (p : x ≤ a) (q : x ≤ y) :
    ∃ u : R, x ≤ u ∧ 0 ≤ a-u ∧ (y ≤ a → y ≤ u) ∧ (z ≤ a → z-y ≤ a-u) := by
  by_cases h : y ≤ a
  · exact ⟨y, by grind⟩
  · exact ⟨a, by grind⟩

theorem weighted_bound (A B C D E F a b c d e f m : R)
    (hs : Small A B C D E F) (hv : Large A B C D E F)
    (ht : SpanningLower m a b c d e f) :
    (A+B+C+D+E+F)*m ≤ 3 * Pay6 A B C D E F a b c d e f := by
  obtain ⟨x,y,z,hxy,hyz,hm,hx,hy,hz⟩ := kruskal _ _ _ _ _ _ _ ht
  unfold LowerSix at hx
  obtain ⟨a0,ax,ap,ay,az⟩ := truncate x y z a (by grind) hxy
  obtain ⟨b0,bx,bp,b_y,bz⟩ := truncate x y z b (by grind) hxy
  obtain ⟨c0,cx,cp,cy,cz⟩ := truncate x y z c (by grind) hxy
  obtain ⟨d0,dx,dp,dy,dz⟩ := truncate x y z d (by grind) hxy
  obtain ⟨e0,ex,ep,ey,ez⟩ := truncate x y z e (by grind) hxy
  obtain ⟨f0,fx,fp,fy,fz⟩ := truncate x y z f (by grind) hxy
  have low := heads A B C D E F a0 b0 c0 d0 e0 f0 x y hs (by unfold LowerSix; grind)
    (by unfold LowerFive at hy ⊢; grind) hxy
  have high := tails A B C D E F (a-a0) (b-b0) (c-c0) (d-d0) (e-e0) (f-f0) (z-y) hs hv
    (by unfold LowerSix; grind) (by unfold LowerCut at hz ⊢; grind) (by grind)
  have hn : 0 ≤ A+B+C+D+E+F := by unfold Small at hs; grind
  have bound := mul_le_mul_of_nonneg_left hm hn
  unfold Pay6 at low high ⊢
  grind


theorem charge (r : R) (hr : r*r=2) (hp : 0 ≤ r) (w : Weights)
    (hw : admissible w = true) (a b c d e f m : R) (hm : 0 ≤ m)
    (ht : SpanningLower m a b c d e f) :
    (60+8*r)*m ≤ 3 * Pay6 (value r w.a) (value r w.b) (value r w.c) (value r w.d) (value r w.e) (value r w.f) a b c d e f := by
  simp only [admissible, edge, vertex, Bool.and_eq_true, and_assoc] at hw
  obtain ⟨goal0,a0,a1,b0,b1,c0,c1,d0,d1,e0,e1,f0,f1,v0,v1,v2,v3⟩ := hw
  replace goal0 := sign_correct r hr hp _ goal0
  replace a0 := sign_correct r hr hp _ a0
  replace a1 := sign_correct r hr hp _ a1
  replace b0 := sign_correct r hr hp _ b0
  replace b1 := sign_correct r hr hp _ b1
  replace c0 := sign_correct r hr hp _ c0
  replace c1 := sign_correct r hr hp _ c1
  replace d0 := sign_correct r hr hp _ d0
  replace d1 := sign_correct r hr hp _ d1
  replace e0 := sign_correct r hr hp _ e0
  replace e1 := sign_correct r hr hp _ e1
  replace f0 := sign_correct r hr hp _ f0
  replace f1 := sign_correct r hr hp _ f1
  replace v0 := sign_correct r hr hp _ v0
  replace v1 := sign_correct r hr hp _ v1
  replace v2 := sign_correct r hr hp _ v2
  replace v3 := sign_correct r hr hp _ v3
  simp only [sub_value, triple_value, total, add_value, obj_value] at goal0 a1 b1 c1 d1 e1 f1 v0 v1 v2 v3
  have h : Small (value r w.a) (value r w.b) (value r w.c) (value r w.d) (value r w.e) (value r w.f) := by
    unfold Small
    grind
  have j : Large (value r w.a) (value r w.b) (value r w.c) (value r w.d) (value r w.e) (value r w.f) := by
    unfold Large
    grind
  have bnd := weighted_bound _ _ _ _ _ _ _ _ _ _ _ _ _ h j ht
  have obj := mul_le_mul_of_nonneg_right (show 60+8*r ≤ (value r w.a)+(value r w.b)+(value r w.c)+(value r w.d)+(value r w.e)+(value r w.f) by grind) hm
  exact le_trans obj bnd

end Four
