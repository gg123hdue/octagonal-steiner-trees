import OctLatticeGermBarrier
import OctLatticeGermEarly
import MarkedGermModel
import MarkedGermTransit
import OctGaugeLevel
import MotionSpokeShort

/-!
The two local sector statements on arbitrary labelled weak disks, before any metric identifications.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

namespace Germ

open Finset Marked
open Motion (XY Mesh mix)
open Motion.Tilt (base)
open Extremal (dev)
open Smooth (G)
open scoped Classical

variable {V W : Type} [DecidableEq V] [DecidableEq W] {D C L R : Complex V}
    {E : Complex W} {p : V → XY} {q : W → XY}

theorem segment_chord {e : Finset V} (u v : Point {e}) : Chord p u v :=
  (singleton_solid e (dev p)).test_direct (mem_singleton_self _)
      (singleton_simplex u.property) (singleton_simplex v.property)

theorem front_segment (e : Finset V) : Front {e} p := by
  intro z x B H h c _ _
  exact ⟨segment_chord _ _,B,⟨c,segment_chord _ _,1,⟨zero_lt_one,le_rfl⟩,by simp [mix]⟩,
    segment_chord _ _⟩

theorem barrier_segment (e : Finset V) : Barrier {e} p := by
  intro z x y H _ _ l _ _ _ _ _
  have d : cost p x y = N (p x.val-p y.val) := by
    have v : cost p x y = N (coord p (pt x) - coord p (pt y)) :=
      intrinsic_same_face (face:=panel {e}) (dev:=develop {e} (dev p))
        (x:=pt x) (y:=pt y) ⟨e,mem_singleton_self _⟩
        (singleton_simplex (pt x).property) (singleton_simplex (pt y).property)
    simpa only [at_mark] using v
  exact (MST.bottle_edge (show 0 ≤ cost p x y from
    (singleton_solid _ _).travel.nn _ _)).trans_lt (d.trans_lt l)

variable {T : Mesh V}

theorem mesh_bott (x y : Label T.faces) :
    bott p x y = MST.bottle (base T p) x.val y.val :=
  FixedType.bott_idx T p x.val y.val

theorem front_mesh (h : Short T p) : Front T.faces p := by
  intro z x B H a b c d
  have level := a.exact
  rw [mesh_bott (T:=T)] at level
  obtain ⟨l,U,k,m,n,q⟩ := h z.val x.val B H a.pos a.arc level b c d
  exact ⟨l,U,⟨k,m,q⟩,n⟩

theorem barrier_mesh (h : Blocked T p) : Barrier T.faces p := by
  intro z x y H a b c d e f g k
  have i := a.exact
  have j := b.exact
  rw [mesh_bott (T:=T)] at i j ⊢
  exact h z.val x.val y.val H a.pos b.pos i j c d e f g k

theorem weak_above (valid : Valid T.faces (dev p)) : Short T p := by
  have s : Stable p (fun D => Front D p) := by
    refine ⟨fun e _ => front_segment e,?_,fun f => f.front,?_⟩
    · intro D g h
      obtain ⟨U,t,v,⟨F⟩⟩ := positive_model g h
      exact F.front (front_mesh (T:=U) (p:=t) (Motion.Spoke.positive_short v))
    exact fun h l r x y => Forked.front x y (.seam h l r)
  intro z x B H a b c d e f
  have k : Tight p (T.idx z) (T.idx x) :=
    ⟨a,b,(mesh_bott (T:=T) (p:=p) _ _).trans c⟩
  have m : Front T.faces p := s.apply T.polygon valid
  obtain ⟨u,U,⟨v,w,q⟩,r⟩ := m _ _ B H k d e f
  exact ⟨u,U,v,w,r,q⟩

theorem weak_gate
    (step : ∀ {W : Type} [DecidableEq W] [Fintype W] {U : Mesh W} {q : W → XY},
      Positive U.faces (dev q) → Blocked U q)
    (valid : Valid T.faces (dev p)) : Barrier T.faces p := by
  have s : Stable p (fun D => Barrier D p) := by
    refine ⟨fun e _ => barrier_segment e,?_,fun f => f.barrier,?_⟩
    · intro D g h
      obtain ⟨U,t,v,⟨F⟩⟩ := positive_model g h
      exact F.barrier (barrier_mesh (T:=U) (p:=t) (step (U:=U) v))
    exact fun h l r x y => Forked.barrier x y (.seam h l r)
  exact s.apply T.polygon valid

end Germ

end
end Oct.Lattice
