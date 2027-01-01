import BridgeProject
/- Distinctness and exact equality of the evaluated six-mark model.
Unoriented rods are represented by their two possible orderings. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

variable {A : Type} {k : Nat}

def swapped (u : A × A) := (u.2,u.1)
def segment (u : A × A) : A × A → Prop :=
  fun p => p=u ∨ p=swapped u

theorem segment_iff (p q : A × A) :
    segment p=segment q ↔ p=q ∨ p=swapped q := by
  constructor
  · intro h
    have e : segment p p := .inl rfl
    rw [h] at e
    exact e
  · intro h
    rcases h with rfl|rfl
    · rfl
    · funext u
      apply propext
      exact or_comm

def distinctXY (p q : XY) := (p.1.sub q.1).apart || (p.2.sub q.2).apart
def distinctRod (p q : XY × XY) :=
  (distinctXY p.1 q.1 || distinctXY p.2 q.2) &&
  (distinctXY p.1 q.2 || distinctXY p.2 q.1)

theorem all_distinct :
    reference.Pairwise (fun p q => distinctXY p q=true) ∧
    network.Pairwise (fun p q => distinctRod p q=true) := by decide +kernel
theorem xy_ne (hr : r*r=2) {p q : XY} (h : distinctXY p q=true) :
    XYvalue r p ≠ XYvalue r q := by
  intro e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [XYvalue] at a b
  rcases Bool.or_eq_true_iff.mp h with u|u
  · have s := value_ne r hr _ u
    rw [eval_sub] at s;grind
  · have s := value_ne r hr _ u
    rw [eval_sub] at s;grind

def asRod (r : R) (v : XY × XY) :=
  segment (XYvalue r v.1,XYvalue r v.2)
theorem rod_ne (hr : r*r=2) {p q : XY × XY} (h : distinctRod p q=true) :
    asRod r p ≠ asRod r q := by
  intro e
  obtain ⟨xy,yx⟩ := Bool.and_eq_true_iff.mp h
  rcases (segment_iff _ _).mp e with g|g
  · obtain ⟨a,b⟩ := Prod.mk.inj g
    rcases Bool.or_eq_true_iff.mp xy with z|z
    · exact xy_ne hr z a
    · exact xy_ne hr z b
  · obtain ⟨a,b⟩ := Prod.mk.inj g
    rcases Bool.or_eq_true_iff.mp yx with z|z
    · exact xy_ne hr z a
    · exact xy_ne hr z b

theorem unique_values (hr : r*r=2) :
    (reference.map (XYvalue r)).Nodup ∧ (network.map (asRod r)).Nodup := by
  constructor
  · exact List.pairwise_map.mpr (all_distinct.1.imp fun h => xy_ne hr h)
  · exact List.pairwise_map.mpr (all_distinct.2.imp fun h => rod_ne hr h)

theorem coincide {xs ys : List A} (unique : xs.Nodup)
    (size : ys.length=xs.length) (covers : ∀ x∈xs, x∈ys) :
    ys.Perm xs ∧ ys.Nodup := by
  suffices exactSize : ys.Perm xs from ⟨exactSize,exactSize.symm.nodup unique⟩
  induction xs generalizing ys with
  | nil =>
    have yy : ys=[] := List.length_eq_zero_iff.mp size
    rw [yy]
  | cons x xs ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp unique
    obtain ⟨l,u,e⟩ := List.mem_iff_append.mp (covers x (by simp))
    subst ys
    have next : ∀ y∈xs,y∈l++u := by
      intro y hy
      have h := covers y (by simp [hy])
      have ne : y≠x := by intro he;exact fresh (he ▸ hy)
      simpa [ne] using h
    have len : (l++u).length=xs.length := by
      simp only [List.length_append,List.length_cons] at size ⊢
      omega
    exact List.perm_middle.trans ((ih nodup len next).cons x)

def canonicalSite (r : R) (k : Nat) (v : Pt R) := normalize r k v.x v.y
def canonicalRod (r : R) (k : Nat) (v : Pt R × Pt R) :=
  segment (canonicalSite r k v.1,canonicalSite r k v.2)

/-- Exact equality as multisets. Site order and rod orientation are free.
The target is scaled by 80 and the physical source by 40. -/
structure ExactModel (r : R) (k : Nat) (d : Sketch (Pt R)) : Prop where
  sites : (d.marks.map (canonicalSite r k)).Perm (reference.map (XYvalue r))
  once : (d.marks.map (canonicalSite r k)).Nodup
  rods : (d.rods.map (canonicalRod r k)).Perm (network.map (asRod r))
  simple : (d.rods.map (canonicalRod r k)).Nodup

theorem exact_model {L U : Branch} {e : Nat} (hr : r*r=2) (hs : s=1)
    {d : Sketch (Pt R)} (im : (unpack (full k L U e)).map (ev r s) = d)
    (p : IsModel r k L U e) : ExactModel r k d := by
  subst d
  subst s
  obtain ⟨ulen,vlen,left,right⟩ := p
  obtain ⟨us,vs⟩ := unique_values hr
  have siteEq :
      (((unpack (full k L U e)).map (ev r 1)).marks.map (canonicalSite r k)).length =
      (reference.map (XYvalue r)).length := by
    simp only [Sketch.map,unpack,List.length_map,ulen];rfl
  have rodEq :
      (((unpack (full k L U e)).map (ev r 1)).rods.map (canonicalRod r k)).length =
      (network.map (asRod r)).length := by
    simp only [Sketch.map,unpack,List.length_map,vlen];rfl
  have u := coincide us siteEq
  have v := coincide vs rodEq
  have marks : ∀ x∈reference.map (XYvalue r), x∈
      ((unpack (full k L U e)).map (ev r 1)).marks.map (canonicalSite r k) := by
    intro x hx
    obtain ⟨x,entry,rfl⟩ := List.mem_map.mp hx
    obtain ⟨p,hp,eq⟩ := left x entry
    exact List.mem_map.mpr ⟨ev r 1 p,List.mem_map.mpr ⟨p,hp,rfl⟩,eq.symm⟩
  have rods : ∀ x∈network.map (asRod r), x∈
      ((unpack (full k L U e)).map (ev r 1)).rods.map (canonicalRod r k) := by
    intro x hx
    obtain ⟨x,entry,rfl⟩ := List.mem_map.mp hx
    obtain ⟨p,hp,eq⟩ := right x entry
    refine List.mem_map.mpr ⟨(ev r 1 p.1,ev r 1 p.2),List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
    symm
    apply (segment_iff _ _).mpr
    rcases eq with ⟨a,b⟩|⟨a,b⟩
    · exact .inl (Prod.ext a b)
    · exact .inr (Prod.ext a b)
  exact ⟨(u marks).1,(u marks).2,(v rods).1,(v rods).2⟩

end Oct.Bridge
