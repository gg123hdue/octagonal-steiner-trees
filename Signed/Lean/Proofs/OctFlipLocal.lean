import OctFlipAlong
import OctFlipReverse

/-! A flip chosen at a collinear face persists on a whole
neighbourhood of weakly oriented drawings. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Marked
open Finset Filter Oct.Motion
open Oct.Extremal (dev)
open scoped Classical Topology

variable {V : Type} [DecidableEq V] {D B : Complex V} {p : V → XY}
  {i j u v : V} {t : ℝ}

def LocalFlip (D B : Complex V) (p : V → XY) : Prop :=
  Valid B (dev p) ∧ Thread D B p ∧ (Positive D (dev p) →
    Positive B (dev p) ∧ Thread B D p)

theorem Cross.stable (c : Cross D (dev p) i j u v) (h : Valid D (dev p)) :
    LocalFlip D (revised D i j u v) p :=
  ⟨c.allowed h,c.thread,fun z => ⟨c.positive z,c.inverse⟩⟩

theorem Quad.stable (c : Quad D (dev p) i j u v t) (h : Valid D (dev p)) :
    LocalFlip D (revised D i j u v) p := by
  refine ⟨c.valid h,c.thread,fun z => ?_⟩
  apply (z.not_flat c.disk _ c.second _).elim
  exact ⟨i,j,v,rfl,by rw [c.on_side,turn_flat]⟩

theorem InsideProjection.local_flip {r : XY}
    (h : InsideProjection r (dev p) i j u v) (g : Polygon D)
    (a : tri i j u ∈ D) (b : tri i j v ∈ D)
    (diff : u ≠ v) (ne : tri i j u ≠ tri i j v) (valid : Valid D (dev p)) :
    LocalFlip D (revised D i j u v) p := by
  have flip : InsideProjection r (dev p) i j v u := ⟨h.2,h.1⟩
  by_cases fv : turn (dev p i) (dev p j) (dev p v) = 0
  · obtain ⟨s,hs,e⟩ := readBetween fv h.2
    exact (Quad.mk g a b diff hs e).stable valid
  by_cases fu : turn (dev p i) (dev p j) (dev p u) = 0
  · obtain ⟨s,hs,e⟩ := readBetween fu h.1
    rw [←revised_swap]
    exact (Quad.mk g b a diff.symm hs e).stable valid
  obtain ⟨O,o⟩ := valid
  rcases o.pair (i:=i) (j:=j) (u:=u) (v:=v) g a b ne rfl rfl with ⟨_,_,f,k⟩|⟨_,_,k,f⟩
  · have rev : turn (dev p j) (dev p i) (dev p v) ≠ 0 := by
      rw [turn_rev,neg_ne_zero]; exact fv
    exact (Cross.mk g a b (h.change (f.lt_of_ne (Ne.symm fu)) (k.lt_of_ne rev.symm))).stable ⟨O,o⟩
  · have rev : turn (dev p j) (dev p i) (dev p u) ≠ 0 := by
      rw [turn_rev,neg_ne_zero]; exact fu
    rw [←revised_swap]
    exact (Cross.mk g b a (flip.change (f.lt_of_ne (Ne.symm fv)) (k.lt_of_ne rev.symm))).stable ⟨O,o⟩

end Oct.Marked
