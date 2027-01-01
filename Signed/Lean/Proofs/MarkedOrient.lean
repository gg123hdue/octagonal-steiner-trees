import MarkedFlip
import OctLatticeFace

/-!
An orientation is a cyclic ordering on each triangle, with opposite
directions on every shared edge. The signed areas are nonnegative.
Unlike weak pairwise area-product tests this condition retains the
orientation constraint even through a string of collapsed triangles.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset

def turn (x y z : Plane) : ℝ := Lattice.det (y.pt-x.pt) (z.pt-x.pt)

theorem turn_rotate (x y z : Plane) : turn y z x = turn x y z := by
  simp only [turn,Lattice.det,Prod.fst_sub,Prod.snd_sub]
  ring

theorem turn_rev (x y z : Plane) : turn y x z = -turn x y z := by
  simp only [turn,Lattice.det,Prod.fst_sub,Prod.snd_sub]
  ring

theorem turn_mid (x y z : Plane) (t : ℝ) :
    turn x (line x y t) z = t * turn x y z := by
  simp [turn,Lattice.det,line]
  ring

theorem turn_end (x y z : Plane) (t : ℝ) :
    turn (line x y t) y z = (1-t) * turn x y z := by
  simp [turn,Lattice.det,line]
  ring

theorem turn_flat (x y : Plane) (t : ℝ) : turn x y (line x y t) = 0 := by
  simp [turn,Lattice.det,line]
  ring

theorem line_reverse (x y : Plane) (t : ℝ) : line y x (1-t) = line x y t := by
  apply Plane.ext
  apply Prod.ext <;> simp [line] <;> ring

variable {V : Type*} [DecidableEq V] {D : Complex V} {a b : Finset V}
  {p : V → Plane} {i j k u v : V}
  {L : Finset (V × V)} {O : Finset V → Finset (V × V)}

def arrows (i j k : V) : Finset (V × V) := {(i,j),(j,k),(k,i)}

def Flat (p : V → Plane) (a : Finset V) : Prop :=
  ∃ i j k, a = {i,j,k} ∧ turn (p i) (p j) (p k) = 0

def Cycle (p : V → Plane) (a : Finset V) (L : Finset (V × V)) : Prop :=
  ∃ i j k, a = {i,j,k} ∧ L = arrows i j k ∧ 0 ≤ turn (p i) (p j) (p k)

structure Orientation (D : Complex V) (p : V → Plane)
    (O : Finset V → Finset (V × V)) : Prop where
  order : ∀ a ∈ D, Cycle p a (O a)
  separate : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Disjoint (O a) (O b)

def Valid (D : Complex V) (p : V → Plane) := ∃ O, Orientation D p O

theorem three_distinct (n : a.card=3) (eq : a={i,j,k}) : i≠j ∧ i≠k ∧ j≠k := by
  subst a
  have pair (x y : V) : ({x,y} : Finset V).card ≤ 2 := Finset.card_le_two
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    simp at n
    have := pair i k
    omega
  · rintro rfl
    have e : ({i,j,i} : Finset V) = {i,j} := by ext; simp;grind
    rw [e] at n
    have := pair i j
    omega
  · rintro rfl
    simp at n
    have := pair i j
    omega

theorem reorder {x y z : V} (n : a.card=3) (eq : a={i,j,k}) (rep : a={x,y,z}) :
    (x=i ∧ y=j ∧ z=k) ∨ (x=j ∧ y=k ∧ z=i) ∨ (x=k ∧ y=i ∧ z=j) ∨
    (x=j ∧ y=i ∧ z=k) ∨ (x=i ∧ y=k ∧ z=j) ∨ (x=k ∧ y=j ∧ z=i) := by
  have hx : x ∈ a := by simp [rep]
  have hy : y ∈ a := by simp [rep]
  have hz : z ∈ a := by simp [rep]
  have ne := three_distinct n rep
  simp only [eq,mem_insert,mem_singleton] at hx hy hz
  grind

theorem arrows_rotate (i j k : V) : arrows j k i = arrows i j k := by
  ext t
  simp only [arrows,mem_insert,mem_singleton]
  grind

theorem Cycle.read (h : Cycle p a L) (n : a.card=3) (eq : a={i,j,k}) :
    (L=arrows i j k ∧ 0 ≤ turn (p i) (p j) (p k)) ∨
    (L=arrows j i k ∧ 0 ≤ turn (p j) (p i) (p k)) := by
  obtain ⟨x,y,z,rep,rfl,hz⟩ := h
  rcases reorder n eq rep with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact Or.inl ⟨rfl,hz⟩
  · exact Or.inl ⟨arrows_rotate _ _ _,by rwa [turn_rotate] at hz⟩
  · exact Or.inl ⟨(arrows_rotate _ _ _).symm,by rwa [turn_rotate]⟩
  · exact Or.inr ⟨rfl,hz⟩
  · exact Or.inr ⟨arrows_rotate _ _ _,by rwa [turn_rotate] at hz⟩
  · exact Or.inr ⟨(arrows_rotate _ _ _).symm,by rwa [turn_rotate]⟩

theorem flat_iff (p : V → Plane) (n : a.card=3) (eq : a={i,j,k}) :
    Flat p a ↔ turn (p i) (p j) (p k) = 0 := by
  constructor
  · rintro ⟨x,y,z,rep,hz⟩
    rcases reorder n eq rep with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact hz
    · rwa [turn_rotate] at hz
    · rwa [turn_rotate]
    · rwa [turn_rev,neg_eq_zero] at hz
    · rwa [turn_rotate,turn_rev,neg_eq_zero] at hz
    · rw [← neg_eq_zero,← turn_rev,turn_rotate]
      exact hz
  · exact fun h => ⟨_,_,_,eq,h⟩

theorem Orientation.pair (o : Orientation D p O) (g : Polygon D)
    (ha : a ∈ D) (hb : b ∈ D) (ne : a≠b) (eq : a={i,j,u}) (eq' : b={i,j,v}) :
    (O a=arrows i j u ∧ O b=arrows j i v ∧
      0 ≤ turn (p i) (p j) (p u) ∧ 0 ≤ turn (p j) (p i) (p v)) ∨
    (O a=arrows j i u ∧ O b=arrows i j v ∧
      0 ≤ turn (p j) (p i) (p u) ∧ 0 ≤ turn (p i) (p j) (p v)) := by
  have dis := disjoint_left.mp (o.separate _ ha _ hb ne)
  rcases (o.order _ ha).read (g.card _ ha) eq with ⟨aa,qa⟩|⟨aa,qa⟩ <;>
    rcases (o.order _ hb).read (g.card _ hb) eq' with ⟨bb,qb⟩|⟨bb,qb⟩
  · exact (dis (a:=(i,j)) (by simp [aa,arrows]) (by simp [bb,arrows])).elim
  · exact Or.inl ⟨aa,bb,qa,qb⟩
  · exact Or.inr ⟨aa,bb,qa,qb⟩
  · exact (dis (a:=(j,i)) (by simp [aa,arrows]) (by simp [bb,arrows])).elim

end Oct.Marked
