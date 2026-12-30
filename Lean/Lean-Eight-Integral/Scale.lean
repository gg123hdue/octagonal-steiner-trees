import Threshold
open Std Lean.Grind
namespace Four
namespace Lattice
open Lean.Grind.OrderedRing
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]


def expand (m : R) (x : Seven R) : Seven R :=
  ⟨m*x.a,m*x.b,m*x.c,m*x.d,m*x.e,m*x.f,m*x.g⟩

theorem scale_base (r m : R) (x : Seven R) (j : Nat) :
    basePrice r (expand m x) j = m * basePrice r x j := by
  simp only [basePrice,face8,scal,expand]
  grind

theorem scale_added (r m : R) (x : Seven R) (i j : Nat) :
    addedPrice r (expand m x) i j = m * addedPrice r x i j := by
  simp only [addedPrice,face8,scal,expand]
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem reflect_order (m a b : R) (hm : 0 < m) :
    (m*a ≤ m*b ↔ a ≤ b) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro he
    have he' := mul_lt_mul_of_pos_left (show b<a by grind) hm
    grind
  · intro h
    exact mul_le_mul_of_nonneg_left h (by grind)

theorem scale_in (m t a : R) (hm : 0 < m) :
    (328440*(m*t) ≤ m*a ↔ 328440*t ≤ a) := by
  rw [show 328440*(m*t)=m*(328440*t) by grind]
  exact reflect_order _ _ _ hm

theorem scale_out (m t a : R) (hm : 0 < m) :
    (m*a ≤ 328440*(m*t) ↔ a ≤ 328440*t) := by
  rw [show 328440*(m*t)=m*(328440*t) by grind]
  exact reflect_order _ _ _ hm

theorem scale_plane (r m t : R) (x : Seven R) (hm : 0 < m) :
    CorrectionCap r (expand m x) (m*t) ↔ CorrectionCap r x t := by
  simp only [CorrectionCap,UnderW,scale_base,scale_added,scale_in m _ _ hm]

theorem scale_old (r m t : R) (x : Seven R) (hm : 0 < m) :
    RepairCap r (expand m x) (m*t) ↔ RepairCap r x t := by
  simp only [RepairCap,UnderW,scale_base,scale_added,scale_in m _ _ hm]

def occurs (r : R) (z : Vec) (strictGap : Bool) : Prop :=
  ∃ l q p, IsDiskEnvelope r (prefixes z) l ∧
    IsPlaneEnvelope r (prefixes z) q ∧ IsRepairEnvelope r (prefixes z) p ∧
    (if strictGap then l<q else l=q) ∧ q<p

theorem descaled (r m b l q p : R) (z : Vec) (s : Bool)
    (hm : 0 < m) (hb : m*b=1)
    (hdl : IsDiskEnvelope r (expand m (prefixes z)) l)
    (hdq : IsPlaneEnvelope r (expand m (prefixes z)) q)
    (hdp : IsRepairEnvelope r (expand m (prefixes z)) p)
    (hlt : if s then l<q else l=q) (hqp : q<p) :
    occurs r z s := by
  have hp : 0<b := by
    apply Classical.byContradiction
    intro h
    have g := mul_nonneg (show 0≤m by grind) (show 0 ≤ -b by grind)
    grind
  have e : ∀ a : R, m*(b*a) = a := by
    intro a
    have he : m*(b*a)=(m*b)*a := by grind
    rw [he,hb]
    grind
  refine ⟨b*l,b*q,b*p,?_,?_,?_,?_,mul_lt_mul_of_pos_left hqp hp⟩
  · have sc : IsDiskEnvelope r (expand m (prefixes z)) (m*(b*l)) := by rw [e]; exact hdl
    simp only [IsDiskEnvelope,DiskBarrier,scale_base,scale_in m _ _ hm,
        scale_out m _ _ hm] at sc
    exact sc
  · constructor
    · apply (scale_plane _ _ _ _ hm).mp
      rw [e]
      exact hdq.1
    · intro t h
      apply (reflect_order _ _ _ hm).mp
      rw [e]
      exact hdq.2 _ ((scale_plane _ _ _ _ hm).mpr h)
  · constructor
    · apply (scale_old _ _ _ _ hm).mp
      rw [e]
      exact hdp.1
    · intro t h
      apply (reflect_order _ _ _ hm).mp
      rw [e]
      exact hdp.2 _ ((scale_old _ _ _ _ hm).mpr h)
  · cases s
    · change l=q at hlt
      exact congrArg (fun a => b*a) hlt
    · exact mul_lt_mul_of_pos_left hlt hp

end Lattice

end Four
