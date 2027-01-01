import BridgeTests
/- Orientation and determinant identities in the physical chart. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}


variable {k : Nat}

theorem rev_chart (base p : Pt R) (pos : Bool) :
    (p.localize (!pos) base).rev = p.localize pos base := by
  cases pos <;> apply Pt.eq <;> simp [Pt.localize,Pt.face,Pt.rev,Pt.minus] <;> grind
theorem move_chart (base u p : Pt R) (pos : Bool) :
    (u.localize pos base).minus (p.localize (!pos) u) = p.localize pos base := by
  cases pos <;> apply Pt.eq <;> simp [Pt.localize,Pt.face,Pt.rev,Pt.minus] <;> grind
theorem ray_chart {base p z v : Pt R} {pos : Bool}
    (h : p.minus z=v.face pos) :
    p.localize pos base=(z.localize pos base).plus v := by
  cases pos <;> apply Pt.eq <;>
    simp [Pt.localize,Pt.face,Pt.rev,Pt.minus,Pt.plus,Pt.mk.injEq] at * <;> grind

/-- The solver receives only the two physical child endpoints.
The raw step coefficients are recovered from their difference. -/
theorem recover {a b : R} {i j : Nat} (hi : i<3) (hj : j=(i+1)%3)
    (l u v : Site) (root : Pt R)
    (left : ev r s l.rev = root.plus (arm i a))
    (right : ev r s (v.minus u) = root.plus (arm j b)) :
    let D := (u.minus l).minus v
    eval r s (diag D j) = a ∧ eval r s (diag D i) = b := by
  have diff : ev r s ((u.minus l).minus v) = (arm i a).minus (arm j b) := by
    rw [ev_sub,ev_sub]
    rw [ev_rev] at left
    rw [ev_sub] at right
    have x₁ := congrArg Pt.x left
    have x₂ := congrArg Pt.x right
    have y₁ := congrArg Pt.y left
    have y₂ := congrArg Pt.y right
    apply Pt.eq <;> simp only [Pt.rev,Pt.minus,Pt.plus] at * <;> grind
  dsimp only
  rw [ev_diag,ev_diag,diff]
  exact det_arms i j hi hj a b

theorem solver (hr : r*r=2) {a b : R} {i j : Nat} (hi : i<3) (hj : j=(i+1)%3)
    (l u v : Site) (root : Pt R)
    (left : ev r s l.rev = root.plus (arm i a))
    (right : ev r s (v.minus u) = root.plus (arm j b)) :
    let D := (u.minus l).minus v
    let d₁ := diag D j
    let d₂ := diag D i
    eval r s (cost d₁ i) = fee r i a ∧ eval r s (cost d₂ j) = fee r j b ∧
      ev r s (l.rev.minus (project d₁ i)) = root := by
  obtain ⟨p,q⟩ := recover hi hj l u v root left right
  dsimp only
  rw [ev_cost hr,ev_cost hr,ev_sub,ev_project,p,q,left]
  refine ⟨rfl,rfl,?_⟩
  apply Pt.eq <;> simp only [Pt.minus,Pt.plus] <;> grind

variable {f : Frame r s k} {pos : Bool} {h : Nat} {z : Pt R}
  {a b : R} {l u : Tree R} {L U : Branch}

theorem transfer (hr : r*r=2) (adj : Adjacent l.finish u.start)
    (pl : Placed f (!pos) l L) :
    let e := stepCode (delta pos l.finish u.start)
    ev r s (point k ((side e).sub L.rim.stop)) =
       (f.atIdx u.start).localize pos (f.atIdx l.start) := by
  dsimp only
  rw [f.eval_point hr,pl.rim,Tree.itinerary,(actual_step adj pos).2,telescope,f.delta]

theorem fit_fork (hr : r*r=2)
    (p : (Tree.joint h z a b l u).Pure f pos)
    (adj : Tree.Consecutive (Tree.joint h z a b l u).labels)
    (pl : Placed f (!pos) l L) (pu : Placed f (!pos) u U) :
    let e := stepCode (delta pos l.finish u.start)
    let B := fork k L U e
    Placed f pos (.joint h z a b l u) B.out ∧
    eval r s B.x=fee r l.col a ∧ eval r s B.y=fee r u.col b := by
  have rim := rim_join p adj
  obtain ⟨hh,hi,hj,_,_,hL,hU,lPure,_⟩ := p
  obtain ⟨_,oriented,hcol,_⟩ := orientation hh hi hj
  let e := stepCode (delta pos l.finish u.start)
  let v := point k ((side e).sub L.rim.stop)
  have ew := transfer hr (Tree.adjacent_join (l:=l) (u:=u) adj).2.2 pl
  have left : ev r s L.top.rev =
      (z.localize pos (f.atIdx l.start)).plus (arm l.col a) := by
    rw [ev_rev,pl.root,rev_chart,ray_chart hL]
  have right : ev r s (v.minus U.top) =
      (z.localize pos (f.atIdx l.start)).plus (arm u.col b) := by
    dsimp only [v,e]
    rw [ev_sub,pu.root,ew,move_chart,ray_chart hU]
  obtain ⟨x,y,root⟩ := solver hr lPure.bounds oriented L.top U.top v _ left right
  dsimp only
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · simp only [fork,pu.colour]; exact hcol.symm
  · simp only [fork,pl.colour,pu.colour,Tree.root]
    exact root
  · simp only [fork,pl.colour,pu.colour,←hcol,pl.rim,pu.rim]
    exact rim
  · simp only [fork,pl.colour,pu.colour]; exact x
  · simp only [fork,pl.colour,pu.colour]; exact y

theorem fork_tests {m : Nat} {S d : R}
    (w : Parameters r s t k) (ok : Budget r m S)
    (p : (Tree.joint h z a b l u).Pure f pos)
    (small : Lower f m S (.joint h z a b l u) d)
    (incoming : 0<d)
    (adj : Tree.Consecutive (Tree.joint h z a b l u).labels)
    (pl : Placed f (!pos) l L) (pu : Placed f (!pos) u U)
    (bl : Build r s t k L (l.rawCost r)) (bu : Build r s t k U (u.rawCost r)) :
    let e := stepCode (delta pos l.finish u.start)
    Realizes r s (fork k L U e).tests := by
  obtain ⟨_,x,y⟩ := fit_fork w.square p adj pl pu
  obtain ⟨lo,up⟩ := physical_bounds ok p small
  obtain ⟨_,_,_,ha,hb,hL,hU,lPure,uPure⟩ := p
  have subl : Lower f m S l (oct r ((l.root f).minus z)) := fun y e c => small y e (.left c)
  have subu : Lower f m S u (oct r ((u.root f).minus z)) := fun y e c => small y e (.right c)
  rw [hL,oct_arm ha] at subl
  rw [hU,oct_arm hb] at subu
  have avl := (remaining ok lPure subl pl bl).1
  have avu := (remaining ok uPure subu pu bu).1
  have wl := (conserved bl).2
  have wu := (conserved bu).2
  rw [pl.size] at wl
  rw [pu.size] at wu
  let e := stepCode (delta pos l.finish u.start)
  let B := fork k L U e
  have fl : B.ux=L.credit.sub B.x := rfl
  have fu : B.vy=U.credit.sub B.y := rfl
  have tot : B.out.credit = B.ux.add B.vy := rfl
  have rem : eval r s B.out.credit =
      ((Tree.joint h z a b l u).count:R)*(28+4*r)-(Tree.joint h z a b l u).rawCost r := by
    rw [tot,fl,fu,eval_add,eval_diff,eval_diff,x,y,Tree.count_join,Tree.rawCost]
    grind
  change Realizes r s B.tests
  unfold Fork.tests
  refine realizes_cons (strong_ok ?_) (realizes_cons (strong_ok ?_)
    (realizes_cons (weak_ok ?_) (realizes_cons (weak_ok ?_)
    (realizes_cons (strong_ok ?_) (realizes_cons (weak_ok ?_) (realizes_nil r s))))))
  · rw [x]; exact strict_fee w.square w.positive ha _
  · rw [y]; exact strict_fee w.square w.positive hb _
  · rw [fl,eval_diff,x]; grind
  · rw [fu,eval_diff,y]; grind
  · rw [rem]; grind
  · rw [eval_diff,eval_unit,rem]; grind

end Oct.Bridge
