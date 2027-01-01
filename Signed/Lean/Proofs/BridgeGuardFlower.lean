import BridgeGuardLine
import OctLatticeTripods
/-! Three disjoint tails determine their boundary order via the comparison polygon. No contact assumptions are made on other boundary vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace Oct.Bridge.Rooted.Guarded
open Oct.Lattice Oct.Marked Oct.Motion
open Oct.Lattice.Wind hiding count
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {A : Motion.Mesh V} {p : V → XY}

variable {d : A.Cycle} {x y : A.Pt} {u v w : Vec} {S K L : Set A.Pt} {i j k : V}

def Splay (x : A.Pt) (S K : Set A.Pt) := ∀ y ∈ S, y ∈ K → y=x

omit [Fintype V] in
theorem Splay.rev (h : Splay x S K) : Splay x K S := fun y a b => h y b a

theorem chain_end {a b : Vec} {E : List Wind.Edge} (h : Wind.Chain a b E) (z : Vec) :
    Wind.points ((z,a)::E) b := by
  induction h generalizing z with
  | nil => exact points_cons.mpr (.inl (right_mem_segment _ _ _))
  | cons _ ih => exact points_cons.mpr (.inr (ih _))

theorem FanPath.end_mem (P : FanPath d p x y u S) : y ∈ S := by
  obtain ⟨b,hb,eq⟩ := P.cover _ (chain_end P.linked _)
  exact (injective d eq) ▸ hb

def FanPath.branch (P : FanPath d p x (A.atLabel i) u S) :
    Wind.Branch (output d x) (mark (d.r i)) where
  next := output d P.next
  tail := P.tail
  path := by
    have h := P.linked
    rw [show output d (A.atLabel i) = mark (d.r i) from A.at_coords (target d) i] at h
    exact h

theorem FanPath.along (P : FanPath d p x (A.atLabel i) u S) (G : Fits A p d) :
    Wind.Along P.branch.ray (G.lift P.face.val u) := by
  obtain ⟨a,pos,eq⟩ := P.starts
  refine ⟨a,pos,?_⟩
  change output d P.next - output d x = _
  rw [← map_diff G P.at₀ P.at₁,eq,Wind.Gauge.lift,(G.linear _).2]

theorem transv (h : Lattice.det u v ≠ 0) : OpenTurn (-u) v := by
  apply transverse
  rw [show Lattice.det (-u) v = -Lattice.det u v by simp [Lattice.det];ring]
  exact neg_ne_zero.mpr h

namespace FanPath
variable (P : FanPath d p x (A.atLabel i) u S) (Q : FanPath d p x (A.atLabel j) v K)

theorem central (hp : Positive A.faces (Motion.Mesh.placement p)) (free : Developed.FreePoint x)
    (h : Lattice.det u v ≠ 0) :
    Wind.Step A.faces p P.face.val (-u) Q.face.val v := by
  obtain ⟨a,ha,eq⟩ := P.starts
  obtain ⟨b,hb,eg⟩ := Q.starts
  exact seam_turn hp P.at₁ P.at₀ Q.at₀ Q.at₁ free ha hb
    (by rw [smul_neg,←eq,neg_sub]) eg (transv h)

theorem share (h : Splay x S K) (z : Vec)
    (a : Wind.points P.branch.all z) (b : Wind.points Q.branch.all z) : z = output d x := by
  obtain ⟨l,hl,el⟩ := P.cover _ a
  obtain ⟨r,hr,er⟩ := Q.cover _ b
  have e := injective d (el.trans er.symm)
  subst r
  exact el.symm.trans (congrArg _ (h _ hl hr))

theorem visible (hn : A.atLabel j ∉ S) : Wind.Visible (mark (d.r j)) P.branch.all := by
  have high (z : Vec) (hz : Wind.points P.branch.all z) : Wind.high (d.r j) z := by
    obtain ⟨b,hb,rfl⟩ := P.cover _ hz
    exact high_at d _ _ (fun r e h => hn ((h.trans (congrArg _ (d.inj e))) ▸ hb))
  exact ⟨tangent (d.r j),fun e he =>
    ⟨high _ ⟨e,he,left_mem_segment _ _ _⟩,high _ ⟨e,he,right_mem_segment _ _ _⟩⟩⟩

include P in
theorem away (free : Developed.FreePoint x) (h : Splay x S K) : A.atLabel i ∉ K :=
  fun b => free (A.idx i) (h _ P.end_mem b).symm

theorem apart (G : Fits A p d) (hp : Positive A.faces (Motion.Mesh.placement p))
    (free : Developed.FreePoint x) (h : Splay x S K) (ne : Lattice.det u v ≠ 0) :
    Wind.Branch.Free P.branch Q.branch := by
  refine ⟨?_,?_,?_,Q.visible (P.away free h),P.visible (Q.away free h.rev)⟩
  · have turn := G.openStep (P.central Q hp free ne) (transv ne)
    rw [G.neg] at turn
    exact Wind.Gauge.scaled_turn turn (P.along G).neg (Q.along G)
  · apply Wind.DisjointArc.separate
    apply Wind.clear
    intro z hz gz
    have eq := P.share Q h z (points_cons.mpr (.inr hz)) gz
    exact P.initial (eq ▸ hz)
  apply Wind.DisjointArc.separate
  apply Wind.clear
  intro z hz gz
  have first : Wind.points P.branch.all z :=
    points_cons.mpr (.inl ((points_cons.mp hz).resolve_right (by simp [Wind.points])))
  have eq := P.share Q h z first (points_cons.mpr (.inr gz))
  exact Q.initial (eq ▸ gz)

include P Q in
theorem distinct (free : Developed.FreePoint x) (h : Splay x S K) :
    d.r i ≠ d.r j := fun e => P.away free h ((d.inj e).symm ▸ Q.end_mem)

include P Q in
theorem order (R : FanPath d p x (A.atLabel k) w L)
    (G : Fits A p d) (hp : Positive A.faces (Motion.Mesh.placement p))
    (free : Developed.FreePoint x) (a : Splay x S K) (b : Splay x K L) (c : Splay x L S)
    (ab : Lattice.det u v ≠ 0) (bc : Lattice.det v w ≠ 0) (ca : Lattice.det w u ≠ 0)
    (cycle : orient u v w = -1) : Around (d.r i) (d.r j) (d.r k) := by
  have i₁ := P.distinct Q free a
  have j₁ := Q.distinct R free b
  have k₁ := R.distinct P free c
  have turn := G.center (P.central Q hp free ab) (Q.central R hp free bc) (R.central P hp free ca)
  have main : orient P.branch.ray Q.branch.ray R.branch.ray = -1 := by
    have hp := P.along G
    have hq := Q.along G
    have hr := R.along G
    rw [orient,hp.neg.left,hq.right,hq.neg.left,hr.right,hr.neg.left,hp.right]
    exact turn.trans cycle
  have high (i : V) : Wind.high (d.r i) (output d x) :=
    high_at d _ _ (fun v _ => free (A.idx v))
  exact around_of_ccw (oriented_ends (P.apart Q G hp free a ab) (Q.apart R G hp free b bc)
    (R.apart P G hp free c ca)
    ⟨tangent _,high i,above i₁,above k₁.symm⟩
    ⟨tangent _,high j,above j₁,above i₁.symm⟩
    ⟨tangent _,high k,above k₁,above j₁.symm⟩ main (distinct_det i₁ j₁ k₁))

end FanPath

end Oct.Bridge.Rooted.Guarded
