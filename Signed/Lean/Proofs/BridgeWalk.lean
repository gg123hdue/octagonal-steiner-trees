import BridgeLattice
/- Independent geometry: actual junction positions and raw signed arms.
   Neither the placement algorithm nor its tables enter the data type. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}


inductive Tree (R : Type) where
  | mark (h : Nat) (site : Idx)
  | joint (h : Nat) (centre : Pt R) (a b : R) (l u : Tree R)

namespace Tree
variable {k : Nat}
def col : Tree R → Nat
  | .mark h _ | .joint h .. => h
def root (f : Frame r s k) : Tree R → Pt R
  | .mark _ v => f.atIdx v
  | .joint _ z .. => z
def start : Tree R → Idx
  | .mark _ v => v
  | .joint _ _ _ _ l _ => l.start
def finish : Tree R → Idx
  | .mark _ v => v
  | .joint _ _ _ _ _ u => u.finish
def labels : Tree R → List Idx
  | .mark _ v => [v]
  | .joint _ _ _ _ l u => l.labels ++ u.labels
def count (x : Tree R) := x.labels.length
def rods (f : Frame r s k) : Tree R → List (Pt R × Pt R)
  | .mark .. => []
  | .joint _ z _ _ l u => l.rods f ++ u.rods f ++ [(z,l.root f),(z,u.root f)]
noncomputable def paid (r : R) : List (Pt R × Pt R) → R
  | [] => 0
  | z::zs => oct r (z.2.minus z.1) + paid r zs
theorem paid_append (r : R) (xs ys : List (Pt R × Pt R)) :
    paid r (xs++ys) = paid r xs + paid r ys := by
  induction xs with
  | nil => simp only [List.nil_append,paid]; grind
  | cons a xs ih => simp only [List.cons_append,paid,ih]; grind

def rawCost (r : R) : Tree R → R
  | .mark .. => 0
  | .joint _ _ a b l u => l.rawCost r + u.rawCost r + fee r l.col a + fee r u.col b

/-- The physical signs of a joint and its children are opposite.
The two directed displacement constraints are in the original chart. -/
def Pure (f : Frame r s k) (pos : Bool) : Tree R → Prop
  | .mark h _ => h<3
  | .joint h z a b l u =>
      h<3 ∧ l.col=(h+1)%3 ∧ u.col=(h+2)%3 ∧ 0<a ∧ 0<b ∧
      (l.root f).minus z = (arm l.col a).face pos ∧
      (u.root f).minus z = (arm u.col b).face pos ∧
      l.Pure f (!pos) ∧ u.Pure f (!pos)

theorem Pure.bounds {f : Frame r s k} {pos : Bool} {x : Tree R} (h : x.Pure f pos) :
    x.col<3 := by
  cases x with
  | mark => exact h
  | joint => exact h.1

theorem Pure.amount {f : Frame r s k} {pos : Bool} {x : Tree R} (h : x.Pure f pos) :
    paid r (x.rods f) = x.rawCost r := by
  induction x generalizing pos with
  | mark => rfl
  | joint h0 z a b l u il iu =>
    obtain ⟨_,_,_,ha,hb,ea,eb,hl,hu⟩ := h
    rw [rods,paid_append,paid_append,il hl,iu hu,paid,paid,paid,ea,eb,
      oct_arm ha,oct_arm hb,rawCost]
    grind

theorem count_join (h : Nat) (P : Pt R) (a b : R) (l u : Tree R) :
    (joint h P a b l u).count=l.count+u.count := by
  simp only [count,labels,List.length_append]
theorem count_pos (x : Tree R) : 0<x.count := by
  induction x with
  | mark => simp [count,labels]
  | joint _ _ _ _ _ _ il iu => rw [count_join];omega
theorem ends (x : Tree R) : ∃ l r, x.labels=x.start::l ∧ x.labels=r++[x.finish] := by
  induction x with
  | mark => exact ⟨[],[],rfl,rfl⟩
  | joint h z a b l u il iu =>
    obtain ⟨left,_,hl,_⟩ := il
    obtain ⟨_,right,_,hu⟩ := iu
    exact ⟨left++u.labels,l.labels++right,by rw [labels,start,hl,List.cons_append],
      by rw [labels,finish,hu,List.append_assoc]⟩

def Consecutive (xs : List Idx) :=
  ∀ left right p q, xs=left++p::q::right → Adjacent p q

theorem adjacent_join {l u : Tree R} (p : Consecutive (l.labels++u.labels)) :
    Consecutive l.labels ∧ Consecutive u.labels ∧ Adjacent l.finish u.start := by
  have h₁ : Consecutive l.labels := by
    intro a b c d h
    apply p a (b++u.labels)
    rw [h,List.append_assoc,List.cons_append,List.cons_append]
  have h₂ : Consecutive u.labels := by
    intro a b c d h
    apply p (l.labels++a) b
    rw [h,List.append_assoc]
  obtain ⟨_,a,_,ha⟩ := l.ends
  obtain ⟨b,_,hb,_⟩ := u.ends
  exact ⟨h₁,h₂,p a b _ _ (by rw [ha,hb,List.append_assoc,List.cons_append,List.nil_append])⟩

/-- The compass directions are global when pos is the incoming sign,
and normalized at pos = true. A half turn does not reverse the list. -/
def heads (pos : Bool) : Tree R → List Nat
  | .mark h _ => [if pos then 3*h else reverseDir (3*h)]
  | .joint _ _ _ _ l u => l.heads (!pos) ++ u.heads (!pos)
def steps (pos : Bool) : Tree R → List Nat
  | .mark .. => []
  | .joint _ _ _ _ l u =>
      l.steps pos ++ stepCode (delta pos l.finish u.start) :: u.steps pos

def turnL (h : Nat) := if h=2 then 2 else 1
def turnM (h : Nat) := if h=1 then 2 else 1
def turnR (h : Nat) := if h=0 then 2 else 1
def enter : Tree R → Nat
  | .mark .. => 0
  | .joint h _ _ _ l _ => l.enter + turnL h
def leave : Tree R → Nat
  | .mark .. => 0
  | .joint h _ _ _ _ u => u.leave + turnR h
def turns : Tree R → List Nat
  | .mark .. => []
  | .joint h _ _ _ l u =>
     l.turns ++ (l.leave + turnM h + u.enter) :: u.turns

def itinerary (pos : Bool) (x : Tree R) : Rim :=
  ⟨delta pos x.start x.finish,x.heads true,x.steps pos,x.turns,x.enter,x.leave⟩

theorem heads_count (pos : Bool) (x : Tree R) : (x.heads pos).length=x.count := by
  induction x generalizing pos with
  | mark => rfl
  | joint _ _ _ _ _ _ il iu =>
    rw [heads,List.length_append,il,iu,count_join]

theorem steps_reversed {x : Tree R} (p : Consecutive x.labels) (pos : Bool) :
    x.steps (!pos)=(x.steps pos).map reverseSide := by
  induction x with
  | mark => rfl
  | joint _ _ _ _ l u il iu =>
    obtain ⟨pl,pu,sep⟩ := adjacent_join (l:=l) (u:=u) p
    rw [steps,steps,List.map_append,List.map_cons,il pl,iu pu,turn_step sep]

theorem heads_reversed {f : Frame r s k} {x : Tree R} {pos : Bool}
    (p : x.Pure f pos) (w : Bool) : x.heads (!w) = (x.heads w).map reverseDir := by
  induction x generalizing pos w with
  | mark h _ =>
    have hh : h<3 := p
    have hh' : h=0 ∨ h=1 ∨ h=2 := by omega
    rcases hh' with g|g|g <;> subst h <;> cases w <;> rfl
  | joint _ _ _ _ l u il iu =>
    obtain ⟨_,_,_,_,_,_,_,pl,pu⟩ := p
    rw [heads,heads,List.map_append,il pl (!w),iu pu (!w)]

end Tree

theorem orientation {h i j : Nat} (hh : h<3) (hi : i=(h+1)%3) (hj : j=(h+2)%3) :
    validPair i j = true ∧ j=(i+1)%3 ∧ h=(j+1)%3 ∧
    between h i=Tree.turnL h ∧ between i j=Tree.turnM h ∧ between j h=Tree.turnR h := by
  have h' : h=0 ∨ h=1 ∨ h=2 := by omega
  subst i; subst j
  rcases h' with v|v|v <;> subst h <;> decide +kernel

theorem rim_join {k : Nat} {f : Frame r s k} {pos : Bool} {h : Nat} {z : Pt R}
    {a b : R} {l u : Tree R}
    (p : (Tree.joint h z a b l u).Pure f pos)
    (w : Tree.Consecutive (Tree.joint h z a b l u).labels) :
    let d := stepCode (delta pos l.finish u.start)
    let shift := (side d).sub (delta (!pos) l.start l.finish)
    mix (l.itinerary (!pos)) (u.itinerary (!pos)) h l.col u.col d shift =
      (Tree.joint h z a b l u).itinerary pos := by
  obtain ⟨hh,hi,hj,_,_,_,_,hl,hu⟩ := p
  obtain ⟨wl,wu,adj⟩ := Tree.adjacent_join (l:=l) (u:=u) w
  obtain ⟨_,_,_,ha,hb,hc⟩ := orientation hh hi hj
  have v := (actual_step adj pos).2
  have sl : l.steps pos = (l.steps (!pos)).map reverseSide := by
    simpa using Tree.steps_reversed wl (!pos)
  have su : u.steps pos = (u.steps (!pos)).map reverseSide := by
    simpa using Tree.steps_reversed wu (!pos)
  dsimp only
  simp only [mix,Tree.itinerary,Tree.start,Tree.finish,Tree.heads,Tree.steps,Tree.turns,
    Tree.enter,Tree.leave,ha,hb,hc,v,telescope,telescope_end,List.map_append]
  rw [sl,su,Tree.heads_reversed hl true,Tree.heads_reversed hu true]
  rfl

end Oct.Bridge
