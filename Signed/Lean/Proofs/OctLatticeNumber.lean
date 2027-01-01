import OctLatticeListing
import MotionBoundary

/-!
A counterclockwise one-based numbering with an arbitrary first label.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Bridge (nextAt)

variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}

theorem number_side {i j : V} (h : Motion.Number.Side D i j) :
    Marked.Rim D {i,j} := by
  obtain ⟨a,ha,hi,hj,uniq⟩ := h
  refine ⟨a,ha,by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; grind,?_⟩
  exact fun b hb sub => uniq b hb (sub (by simp)) (sub (by simp))

theorem from_circular (c : Motion.Number.Circular D) :
    ∃ L : Listing D, ∀ x, L.index x = c.r x + 1 := by
  let n := count D
  let f (i : Label D) : Fin n := ⟨c.r i.val,c.bound _ i.property⟩
  have hn : 3 ≤ n := c.many
  have inj : Function.Injective f := fun i j he =>
    Subtype.ext (c.inj _ i.property _ j.property (congrArg Fin.val he))
  have sur : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [Label,n,count]⟩).2
  choose g hg using sur
  let keyF (i : ℕ) := g ⟨if i ≤ n then i-1 else 0,by split <;> omega⟩
  let key (i : ℕ) := (keyF i).val
  have mem (i : ℕ) : key i ∈ vertices D := (keyF i).property
  have atKey (i : ℕ) (hi : ValidKey n i) : c.r (key i)+1 = i := by
    let k : Fin n := ⟨if i ≤ n then i-1 else 0,by split <;> omega⟩
    have e : c.r (key i) = k.val := congrArg Fin.val (hg k)
    have hp := hi.1
    rw [e]
    dsimp only [k]
    rw [ite_eq_left hi.2]
    omega
  have range (x : V) (hx : x ∈ vertices D) : ValidKey n (c.r x + 1) :=
    ⟨Nat.succ_pos _,c.bound x hx⟩
  have atVertex (x : V) (hx : x ∈ vertices D) : key (c.r x + 1) = x :=
    c.inj _ (mem _) _ hx (Nat.succ.inj (atKey _ (range x hx)))
  refine ⟨⟨key,fun x => c.r x + 1,hn,mem,range,atKey,atVertex,?_⟩,fun _ => rfl⟩
  intro i hi
  have a := atKey _ hi
  have b := atKey _ hi.next
  have ne : key i ≠ key (nextAt n i) := by
    intro eq
    rw [eq] at a
    exact hi.ne_next hn (a.symm.trans b)
  apply number_side
  apply (c.contact _ (mem _) _ (mem _) ne).mpr
  change Motion.Number.Near n (c.r (key i)) (c.r (key (nextAt n i)))
  unfold Motion.Number.Near
  unfold nextAt at *
  split_ifs at * <;> omega

/-- Any specified label can be kept first, including after reflection
of the geometric chart. -/
theorem orient_from (d : Polygon D) (h : Regular D p) (v : Label D) :
    ∃ L : Listing D, L.name 1 = v ∧ L.Forward p := by
  obtain ⟨c⟩ := Motion.Number.order_exists d
  obtain ⟨L,idx⟩ := from_circular (c.beginAt v.val v.property)
  have a := L.atVertex v.val v.property
  rw [idx,c.begin_zero] at a
  rcases L.orient d h with f|f
  · exact ⟨L,Subtype.ext a,f⟩
  · exact ⟨L.reverse,Subtype.ext a,f⟩

end
end Oct.Lattice
