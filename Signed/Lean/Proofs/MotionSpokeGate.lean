import MotionSpokeWedge
import OctLatticeGermGate
import BridgeBare
import BridgeStrand

/-! Strict bottleneck comparison across two visible radii in a
supported sector. The two radii may coincide or lie
on exposed edges. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Oct.MST Oct.Lattice Oct.Bridge.Rooted
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V}
    {p : V → XY} {z x y : V} {H : Form}

theorem supported_radial (hp : Positive T.faces (Mesh.placement p))
    (left : Sight T p (T.atLabel z) (T.atLabel x))
    (right : Sight T p (T.atLabel z) (T.atLabel y))
    (hx : 0 < H (p x - p z)) (hy : 0 < H (p y - p z))
    (path : Above T p z H (T.atLabel x) (T.atLabel y)) :
    Oct.Bridge.Collapse.Radial (Tilt.base T p) x y
      (N (p x - p z)) (N (p y - p z)) (N (p x - p y)) := by
  let S := T.surface 0 p hp
  have xz : z ≠ x := fun eq => by simp [eq] at hx
  have yz : z ≠ y := fun eq => by simp [eq] at hy
  obtain ⟨a,u⟩ := chord_exists S (S.pos (T.at_inj.ne xz)) (Eq.symm left)
  obtain ⟨b,v⟩ := chord_exists S (S.pos (T.at_inj.ne yz)) (Eq.symm right)
  obtain ⟨t,⟨lo,hi⟩,direct,k,pin⟩ := transverse hp left right hx hy path u v
  rcases hi.eq_or_lt with eq|lt
  · rw [eq,u.finish,v.finish] at direct
    have val := oct_direct direct
    rw [T.at_coords,T.at_coords] at val
    exact .full val.le
  have tt : t ∈ Set.Icc (0:ℝ) 1 := ⟨lo.le,lt.le⟩
  have la : Strand T p (T.atLabel z) (T.atLabel x) a := ⟨u.start,u.finish,u.cont,u.line⟩
  have lb : Strand T p (T.atLabel z) (T.atLabel y) b := ⟨v.start,v.finish,v.cont,v.line⟩
  refine .stop k t (T.oct p (a t) (T.atLabel k)) (T.oct p (T.atLabel k) (b t))
    lo lt (T.polygon.joined _ _ _).nonneg (T.polygon.joined _ _ _).nonneg ?_ ?_ ?_
  · rw [oct_on hp direct pin,oct_direct direct,la.line _ tt,lb.line _ tt,
      T.at_coords,T.at_coords,T.at_coords,
      show mix t (p z) (p x) - mix t (p z) (p y) = t • (p x - p y) by
        unfold mix; module,N_smul,abs_of_pos lo]
  · have side := la.right tt
    rw [la.exact_cost,T.at_coords,T.at_coords,N_sub_comm] at side
    rw [← side,T.oct_symm p (a t) (T.atLabel x)]
    exact T.oct_triangle p _ _ _
  · have side := lb.right tt
    rw [lb.exact_cost,T.at_coords,T.at_coords,N_sub_comm] at side
    rw [← side,add_comm]
    exact T.oct_triangle p _ _ _

theorem positive_blocked (hp : Positive T.faces (Oct.Extremal.dev p)) :
    Oct.Lattice.Germ.Blocked T p := by
  intro z x y H px py _ _ gap left right hx hy path
  exact (supported_radial hp left right hx hy path).strict px.le py.le (N_nonneg _) gap

end Oct.Motion.Spoke
