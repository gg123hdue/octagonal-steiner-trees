import BridgeCutSides
/-! Binary grafting in the exact outgoing-equivalence representation, with the new top edge carrying its own sign and colour. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray XY)
open Oct.Marked Oct.Smooth
open Oct.Extremal (dev cost plain plain_ultra)
open Oct.Arbor (anchors)
open scoped Classical


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m n : Option M}
  {u v w : Limb M J}

namespace Join

variable {N K : Type} {X : Type*}

abbrev Pin (M N : Type) := M ⊕ N
abbrev Hub (J K : Type) := Option (J ⊕ K)
abbrev Edge (M J N K : Type) := Pin M N ⊕ Hub J K

def left (N K : Type) : M ⊕ J → Edge M J N K
  | .inl m => .inl (.inl m)
  | .inr j => .inr (some (.inl j))

def right (M J : Type) : N ⊕ K → Edge M J N K
  | .inl n => .inl (.inr n)
  | .inr k => .inr (some (.inr k))

def graft (r : X) (f : M ⊕ J → X) (h : N ⊕ K → X) : Edge M J N K → X
  | .inl (.inl m) => f (.inl m)
  | .inl (.inr n) => h (.inl n)
  | .inr none => r
  | .inr (some (.inl j)) => f (.inr j)
  | .inr (some (.inr k)) => h (.inr k)

@[simp] theorem graft_left (r : X) (f : M ⊕ J → X) (h : N ⊕ K → X) (e : M ⊕ J) :
    graft r f h (left N K e) = f e := by cases e <;> rfl

@[simp] theorem graft_right (r : X) (f : M ⊕ J → X) (h : N ⊕ K → X) (e : N ⊕ K) :
    graft r f h (right M J e) = h e := by cases e <;> rfl

theorem cases_on (e : Edge M J N K) :
    e = .inr none ∨ (∃ a, e = left N K a) ∨ (∃ b, e = right M J b) := by
  rcases e with (m|n)|(_|j|k)
  · exact .inr (.inl ⟨.inl m,rfl⟩)
  · exact .inr (.inr ⟨.inl n,rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl ⟨.inr j,rfl⟩)
  · exact .inr (.inr ⟨.inr k,rfl⟩)

def first (K : Type) : Option (J × Bool) → Option (Hub J K × Bool)
  | none => some (none,true)
  | some (j,b) => some (some (.inl j),b)

def second (J : Type) : Option (K × Bool) → Option (Hub J K × Bool)
  | none => some (none,false)
  | some (k,b) => some (some (.inr k),b)

variable (L : Topology M J) (R : Topology N K)

def outgoing : Option (Hub J K × Bool) → Edge M J N K
  | none => .inr none
  | some (none,true) => left N K (L.outgoing none)
  | some (none,false) => right M J (R.outgoing none)
  | some (some (.inl j),b) => left N K (L.child j b)
  | some (some (.inr k),b) => right M J (R.child k b)

def incoming := graft none (first K ∘ L.outgoing.symm) (second J ∘ R.outgoing.symm)

def slots : Option (Hub J K × Bool) ≃ Edge M J N K where
  toFun := outgoing L R
  invFun := incoming L R
  left_inv := by
    rintro (_|⟨_|j|k,b⟩)
    · rfl
    · cases b <;> simp [outgoing,incoming] <;> rfl
    · simp [outgoing,incoming,Motion.Tree.child]; rfl
    · simp [outgoing,incoming,Motion.Tree.child]; rfl
  right_inv := by
    intro e
    rcases cases_on e with rfl|⟨a,rfl⟩|⟨b,rfl⟩
    · rfl
    · obtain ⟨x,rfl⟩ := L.outgoing.surjective a
      simp only [incoming,graft_left,Function.comp_apply,Equiv.symm_apply_apply]
      cases x <;> rfl
    · obtain ⟨x,rfl⟩ := R.outgoing.surjective b
      simp only [incoming,graft_right,Function.comp_apply,Equiv.symm_apply_apply]
      cases x <;> rfl

structure Ready (s : ℝ) (c : Colour) : Prop where
  sign : s * s = 1
  a : L.sgn (L.outgoing none) = -s
  b : R.sgn (R.outgoing none) = -s
  ca : c ≠ L.colour (L.outgoing none)
  cb : c ≠ R.colour (R.outgoing none)
  ab : L.colour (L.outgoing none) ≠ R.colour (R.outgoing none)

variable {L R} {s : ℝ} {c : Colour}
def inside (r : Ready L R s c) : Topology (Pin M N) (Hub J K) where
  outgoing := slots L R
  depth := graft 0 (fun e => L.depth e + 1) (fun e => R.depth e + 1)
  step := by
    rintro (_|j|k) b
    · cases b
      · change 0 < graft 0 _ (fun e => R.depth e + 1) (right M J (R.outgoing none))
        rw [graft_right];omega
      · change 0 < graft 0 (fun e => L.depth e + 1) _ (left N K (L.outgoing none))
        rw [graft_left];omega
    · change L.depth (.inr j)+1 < graft 0 (fun e => L.depth e + 1) _ (left N K (L.child j b))
      rw [graft_left];exact Nat.succ_lt_succ (L.step j b)
    · change R.depth (.inr k)+1 < graft 0 _ (fun e => R.depth e + 1) (right M J (R.child k b))
      rw [graft_right];exact Nat.succ_lt_succ (R.step k b)
  sgn := graft s L.sgn R.sgn
  unit e := by
    rcases cases_on e with rfl|⟨a,rfl⟩|⟨b,rfl⟩
    · exact r.sign
    · rw [graft_left];exact L.unit _
    · rw [graft_right];exact R.unit _
  flip := by
    rintro (_|j|k) b
    · cases b
      · change graft s L.sgn R.sgn (right M J (R.outgoing none)) = -s
        rw [graft_right,r.b]
      · change graft s L.sgn R.sgn (left N K (L.outgoing none)) = -s
        rw [graft_left,r.a]
    · change graft s L.sgn R.sgn (left N K (L.child j b)) = -L.sgn (.inr j)
      rw [graft_left];exact L.flip _ _
    · change graft s L.sgn R.sgn (right M J (R.child k b)) = -R.sgn (.inr k)
      rw [graft_right];exact R.flip _ _
  colour := graft c L.colour R.colour
  before := by
    rintro (_|j|k) b
    · cases b
      · change c ≠ graft c L.colour R.colour (right M J (R.outgoing none))
        rw [graft_right];exact r.cb
      · change c ≠ graft c L.colour R.colour (left N K (L.outgoing none))
        rw [graft_left];exact r.ca
    · change L.colour (.inr j) ≠ graft c L.colour R.colour (left N K (L.child j b))
      rw [graft_left];exact L.before _ _
    · change R.colour (.inr k) ≠ graft c L.colour R.colour (right M J (R.child k b))
      rw [graft_right];exact R.before _ _
  after := by
    rintro (_|j|k)
    · change graft c L.colour R.colour (left N K (L.outgoing none)) ≠
        graft c L.colour R.colour (right M J (R.outgoing none))
      rw [graft_left,graft_right];exact r.ab
    · change graft c L.colour R.colour (left N K (L.child j true)) ≠
        graft c L.colour R.colour (left N K (L.child j false))
      rw [graft_left,graft_left];exact L.after _
    · change graft c L.colour R.colour (right M J (R.child k true)) ≠
        graft c L.colour R.colour (right M J (R.child k false))
      rw [graft_right,graft_right];exact R.after _

end Join

end Oct.Bridge.Rooted
