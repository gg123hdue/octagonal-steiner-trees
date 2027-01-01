import BridgeGuardFlower
/-! A radial tip between two arms and the endpoint in the opposite branch form a tested pair, even when the third branch meets the radial tip. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace Oct.Bridge.Rooted.Guarded
open Oct.Lattice Oct.Marked Oct.Motion
open Oct.Lattice.Wind hiding count
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {A : Motion.Mesh V} {p : V → XY}

variable {u v w z : Vec} {i j k l : V}

theorem cone_order (uv : 0 < Lattice.det u v) (vw : 0 < Lattice.det v w)
    (uw : 0 < Lattice.det u w) : orient u v w = -1 := by
  have h := in_half (t:=u-w) (x:=u) (y:=v) (z:=w)
    (by simp [Lattice.det] at uw ⊢;linarith)
    (by simp [Lattice.det] at uv vw ⊢;linarith)
    (by simp [Lattice.det] at uw ⊢;linarith)
  have eq : Wind.count u (-w) = Wind.count (-u) w := by
    rw [← both_neg u (-w),neg_neg]
  rw [orient,antisymm u (-w),eq,count_opposite uv,count_opposite vw,count_opposite uw]
  omega

theorem guarded {c d : A.Cycle} {B : Finset V} (choice : d=c ∨ d=backwards c)
    (a : i ∈ B) (b : j ∈ B) (m : k ∈ B)
    (one : Around (d.r i) (d.r j) (d.r k)) (two : Around (d.r i) (d.r l) (d.r j)) :
    Guard.Test B c.r k l := by
  obtain ⟨ik,jk⟩ := Flux.insert_between two one
  have ki : Around (d.r k) (d.r i) (d.r l) := by unfold Around at ik ⊢;tauto
  refine ⟨m,?_,.inr ?_⟩
  · intro eq
    subst k
    unfold Around at ki
    omega
  rcases choice with rfl | rfl
  · exact ⟨⟨i,a,ki⟩,⟨j,b,jk⟩⟩
  exact ⟨⟨j,b,(opposite c _ _ _).mp jk⟩,⟨i,a,(opposite c _ _ _).mp ki⟩⟩

def Turns (u v w : Vec) := 0 < Lattice.det u v ∧ 0 < Lattice.det v w ∧ 0 < Lattice.det w u

def StrictlyBetween (u z v : Vec) := ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ z = a • u + b • v

theorem StrictlyBetween.rev (h : StrictlyBetween u z v) : StrictlyBetween v z u := by
  obtain ⟨a,b,p,q,e⟩ := h
  exact ⟨b,a,q,p,e.trans (add_comm _ _)⟩

theorem StrictlyBetween.orient (h : StrictlyBetween u z v) (pos : 0 < Lattice.det u v) :
    0 < Lattice.det u z ∧ 0 < Lattice.det z v := by
  obtain ⟨a,b,p,q,rfl⟩ := h
  rw [show Lattice.det u (a • u + b • v) = b * Lattice.det u v by simp [Lattice.det]; ring,
    show Lattice.det (a • u + b • v) v = a * Lattice.det u v by simp [Lattice.det]; ring]
  exact ⟨mul_pos q pos,mul_pos p pos⟩

theorem StrictlyBetween.det (h : StrictlyBetween u z v) (ne : Lattice.det u v ≠ 0) :
    Lattice.det u z ≠ 0 ∧ Lattice.det v z ≠ 0 := by
  rcases lt_or_gt_of_ne ne with l|r
  · have q := h.rev.orient (by rw [det_rev];exact neg_pos.mpr l)
    exact ⟨by rw [det_rev];exact neg_ne_zero.mpr q.2.ne',q.1.ne'⟩
  have q := h.orient r
  exact ⟨q.1.ne',by rw [det_rev];exact neg_ne_zero.mpr q.2.ne'⟩

variable {c d : A.Cycle} {B : Finset V} {x : A.Pt} {S K L H : Set A.Pt}

theorem positive_cross (P : FanPath d p x (A.atLabel i) u S)
    (Q : FanPath d p x (A.atLabel j) v K) (R : FanPath d p x (A.atLabel k) w L)
    (Z : FanPath d p x (A.atLabel l) z H) (G : Fits A p d) (choice : d=c ∨ d=backwards c)
    (hp : Positive A.faces (Motion.Mesh.placement p)) (free : Developed.FreePoint x)
    (a : i ∈ B) (b : j ∈ B) (m : k ∈ B)
    (pq : Splay x S K) (qr : Splay x K L) (rp : Splay x L S)
    (pz : Splay x S H) (qz : Splay x K H)
    (tri : Turns u v w) (inside : StrictlyBetween u z v) : Guard.Test B c.r k l := by
  obtain ⟨uv,vw,wu⟩ := tri
  obtain ⟨uz,zv⟩ := inside.orient uv
  exact guarded choice a b m
    (P.order Q R G hp free pq qr rp uv.ne' vw.ne' wu.ne' (orient_pos uv vw wu))
    (P.order Z Q G hp free pz qz.rev pq.rev uz.ne' zv.ne'
      (by rw [det_rev];exact neg_ne_zero.mpr uv.ne') (cone_order uz zv uv))

theorem cross (P : FanPath d p x (A.atLabel i) u S)
    (Q : FanPath d p x (A.atLabel j) v K) (R : FanPath d p x (A.atLabel k) w L)
    (Z : FanPath d p x (A.atLabel l) z H) (G : Fits A p d) (choice : d=c ∨ d=backwards c)
    (hp : Positive A.faces (Motion.Mesh.placement p)) (free : Developed.FreePoint x)
    (a : i ∈ B) (b : j ∈ B) (m : k ∈ B)
    (pq : Splay x S K) (qr : Splay x K L) (rp : Splay x L S)
    (pz : Splay x S H) (qz : Splay x K H)
    (tri : Turns u v w ∨ Turns v u w) (inside : StrictlyBetween u z v) :
    Guard.Test B c.r k l := by
  rcases tri with h|h
  · exact positive_cross P Q R Z G choice hp free a b m pq qr rp pz qz h inside
  exact positive_cross Q P R Z G choice hp free b a m pq.rev rp.rev qr.rev qz pz h inside.rev

end Oct.Bridge.Rooted.Guarded
