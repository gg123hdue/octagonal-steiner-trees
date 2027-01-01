import BridgeBuild
/- Rejoin the two physical sides with the reflected second chart.
Both zero offset and positive price follow from the actual displacement. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

variable {k : Nat} {f : Frame r s k} {x y : Tree R} {L U : Branch} {c : R}
def jump (x y : Tree R) := stepCode (delta true x.finish y.start)
def closedStep (x y : Tree R) := stepCode (delta true y.finish x.start)

theorem bridge_shift (pl : Placed f true x L) (step : Adjacent x.finish y.start) :
    displacement L (jump x y)=delta true x.start y.start := by
  rw [displacement,jump,pl.rim,Tree.itinerary,(actual_step step true).2]
  simp [delta,Idx.add,Idx.sub];grind

theorem bridge_close (pl : Placed f true x L) (pu : Placed f false y U)
    (step : Adjacent x.finish y.start) (last : Adjacent y.finish x.start) :
    returns L U (jump x y) = true := by
  unfold returns
  apply List.any_eq_true.mpr
  refine ⟨closedStep x y,?_,?_⟩
  · have e : closedStep x y < 6 := (actual_step last true).1
    simp [directions];omega
  · rw [decide_eq_true_eq,closedStep,(actual_step last true).2,
      bridge_shift pl step,pu.rim,Tree.itinerary]
    simp [delta,Idx.sub];grind

theorem bridge_base (hr : r*r=2) (pl : Placed f true x L) (step : Adjacent x.finish y.start) :
    ev r s (point k (displacement L (jump x y))) =
      (f.atIdx y.start).localize true (f.atIdx x.start) := by
  rw [bridge_shift pl step,f.eval_point hr,f.delta]

theorem bridge_length (hr : r*r=2) (px : x.Pure f true)
    (pl : Placed f true x L) (pu : Placed f false y U)
    (step : Adjacent x.finish y.start)
    (rod : (y.root f).minus (x.root f) = arm x.col c) :
    let B := bridge k L U (jump x y)
    eval r s B.offset=0 ∧ eval r s B.price=fee r x.col c := by
  let m := ((point k (displacement L (jump x y))).minus L.top).minus U.top
  have d : ev r s m = arm x.col c := by
    unfold m
    rw [ev_sub,ev_sub,bridge_base hr pl step,pl.root,pu.root,←rod]
    apply Pt.eq <;> simp [Pt.localize,Pt.face,Pt.rev,Pt.minus] <;> grind
  change eval r s (diag m L.col) = 0 ∧
    eval r s (cost (diag m ((L.col+1)%3)) L.col) = fee r x.col c
  obtain ⟨a,b⟩ := det_aligned _ px.bounds c
  rw [ev_cost hr,ev_diag,ev_diag,d,pl.colour,a,b]
  trivial

def together (f : Frame r s k) (x y : Tree R) :=
  (x.sketch f).join (y.sketch f) [(x.root f,y.root f)]
noncomputable def total (f : Frame r s k) (x y : Tree R) :=
  Tree.paid r (together f x y).rods
noncomputable def wire (f : Frame r s k) (x y : Tree R) :=
  oct r ((y.root f).minus (x.root f))

theorem total_value (px : x.Pure f true) (py : y.Pure f false) :
    total f x y=x.rawCost r+y.rawCost r+wire f x y := by
  change Tree.paid r (x.rods f++y.rods f++[(x.root f,y.root f)])=_
  rw [Tree.paid_append,Tree.paid_append,px.amount,py.amount,Tree.paid,Tree.paid,wire]
  grind

theorem measured_wire (rod : (y.root f).minus (x.root f) = arm x.col c) (hc : 0<c) :
    wire f x y=fee r x.col c := by
  rw [wire,rod]
  exact oct_arm hc r x.col true

theorem bridge_tests {B : Bar} {c : R}
    (zero : eval r s B.offset=0) (pos : 0<c) (cost : eval r s B.price=c)
    (left : B.availL=L.credit.sub B.price)
    (right : B.availR=U.credit.sub B.price)
    (hl : c ≤ eval r s L.credit) (hu : c ≤ eval r s U.credit) :
    Realizes r s (admissibleBar B) := by
  refine realizes_cons (weak_ok ?_) (realizes_cons (weak_ok ?_) (realizes_cons (weak_ok ?_)
    (realizes_cons (weak_ok ?_) (realizes_cons (strong_ok ?_) (realizes_nil r s)))))
  · rw [zero];grind
  · rw [eval_opposite,zero];grind
  · rw [left,eval_diff,cost];grind
  · rw [right,eval_diff,cost];grind
  · rw [cost];exact pos

def relative (base v : Pt R) := v.localize true base
def localView (f : Frame r s k) (x y : Tree R) :=
  (together f x y).map (relative (f.atIdx x.start))

theorem match_full (hr : r*r=2) (step : Adjacent x.finish y.start)
    (pl : Placed f true x L) (pu : Placed f false y U)
    (ml : Matching f true x L) (mu : Matching f false y U) :
    (unpack (full k L U (jump x y))).map (ev r s) = localView f x y := by
  have d := bridge_base hr pl step
  have moved := Matching.transfer (pos:=true) mu d
  rw [full,unpack_attach,Sketch.joins,ml,moved,localView,together,Sketch.joins]
  simp only [List.map_cons,List.map_nil,ev_sub,d,pl.root,pu.root,relative]
  rw [show ((f.atIdx y.start).localize true (f.atIdx x.start)).minus
          ((y.root f).localize false (f.atIdx y.start)) =
          (y.root f).localize true (f.atIdx x.start) from move_chart _ _ _ true]
  rfl

end Oct.Bridge
