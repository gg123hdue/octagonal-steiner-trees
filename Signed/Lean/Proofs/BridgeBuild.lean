import BridgeImage
import BridgeSegment
/- Main recursive construction. Input is a physical branch in an
actual block, with lower bounds on the two sides of physical cuts. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

variable {k m : Nat} {f : Frame r s k} {pos : Bool} {S d : R}
  {h : Nat} {z : Pt R} {a b : R} {l u x : Tree R}

def Covered (r t : R) (k : Nat) (pos : Bool) (x : Tree R) :=
  k<4 ∨ ∃ (G : Geometry r t k) (i : Nat), Segment G pos x i

theorem Covered.divide (p : Covered r t k pos (.joint h z a b l u)) :
    Covered r t k (!pos) l ∧ Covered r t k (!pos) u := by
  rcases p with small|⟨G,i,v⟩
  · exact ⟨.inl small,.inl small⟩
  · exact ⟨.inr ⟨G,i,v.divide.1⟩,.inr ⟨G,i+l.count,v.divide.2⟩⟩

theorem Covered.press (p : Covered r t k pos x)
    (hr : r*r=2) (g : x.Pure f pos) :
    HasForces r t k (x.itinerary pos) := by
  rcases p with small|⟨G,i,v⟩
  · exact ⟨[],by simp [demandTests,small],realizes_nil r t⟩
  · exact v.forces hr g

theorem assemble (w : Parameters r s t k) (ok : Budget r m S)
    (p : x.Pure f pos) (adj : Tree.Consecutive x.labels)
    (small : Lower f m S x d) (incoming : 0<d)
    (block : Covered r t k pos x) :
    ∃ L, Placed f pos x L ∧ Matching f pos x L ∧ Build r s t k L (x.rawCost r) := by
  induction x generalizing pos d with
  | mark h v =>
    exact ⟨single h,Placed.mark f h v pos,match_tip f pos h v,.leaf h p (w.seeds h)⟩
  | joint h z a b l u il iu =>
    obtain ⟨lb,ub⟩ := block.divide
    obtain ⟨la,ua,step⟩ := Tree.adjacent_join (l:=l) (u:=u) adj
    obtain ⟨hh,hi,hj,ha,hb,hL,hU,lPure,uPure⟩ :=
      (show (Tree.joint h z a b l u).Pure f pos from p)
    have subl : Lower f m S l (oct r ((l.root f).minus z)) := fun y e c => small y e (.left c)
    have subu : Lower f m S u (oct r ((u.root f).minus z)) := fun y e c => small y e (.right c)
    have lp : 0 < oct r ((l.root f).minus z) := by
      rw [hL,oct_arm ha]; exact strict_fee w.square w.positive ha _
    have up : 0 < oct r ((u.root f).minus z) := by
      rw [hU,oct_arm hb]; exact strict_fee w.square w.positive hb _
    obtain ⟨L,pl,ml,bl⟩ := il lPure la subl lp lb
    obtain ⟨U,pu,mu,bu⟩ := iu uPure ua subu up ub
    obtain ⟨place,x,y⟩ := fit_fork w.square p adj pl pu
    have toll := fork_tests w ok p small incoming adj pl pu bl bu
    let e := stepCode (delta pos l.finish u.start)
    have orient : validPair L.col U.col = true := by
      rw [pl.colour,pu.colour];exact (orientation hh hi hj).1
    have valid : HasForces r t k (fork k L U e).out.rim := by
      rw [place.rim];exact block.press w.square p
    have build := Build.node e bl bu orient (actual_step step pos).1 toll valid
    rw [x,y] at build
    exact ⟨_,place,match_joint bl bu pl pu ml mu (transfer w.square step pl) place,build⟩

end Oct.Bridge
