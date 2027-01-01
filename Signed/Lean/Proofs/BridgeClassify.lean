import BridgeChord
/-! Collapse of four or more signed arms forces exactly a pure orthogonal cross. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Collapse
open Oct.Lattice
open Oct.Motion (Colour ray)

variable {ι : Type*} [Fintype ι] {t : ℝ} {d : ι → Code}

theorem colours (c : Colour) : c=0 ∨ c=1 ∨ c=2 := by fin_cases c <;> decide

def rect (i : Colour) (a : Bool × Bool) : Code :=
  (a.1,if a.2 then 2 else i)
def Rectangle (d : ι → Code) (a : Colour) : Prop :=
  ∃ e : ι ≃ Bool × Bool, ∀ i, d i = rect a (e i)

namespace Star
variable (S : Star t d) (many : 4 ≤ Fintype.card ι)
include S many

theorem distinct : ¬ (∀ i j, (d i).1=(d j).1) := by
  intro eq
  have inj : Function.Injective (fun i => (d i).2) :=
    fun i j h => S.injective (Prod.ext (eq i j) h)
  have b := Fintype.card_le_of_injective _ inj
  simp at b
  omega

theorem not_one : ¬ (∀ i j, (d i).2=(d j).2) := by
  intro eq
  have inj : Function.Injective (fun i => (d i).1) :=
    fun i j h => S.injective (Prod.ext h (eq i j))
  have b := Fintype.card_le_of_injective _ inj
  simp at b
  omega

theorem no_colour {a : Colour} (conflict : ∀ i j,
    (d i).1 ≠ (d j).1 → (d i).2=a → (d j).2=a) (i : ι) : (d i).2≠a := by
  intro hi
  by_cases eq : ∀ j, (d i).1=(d j).1
  · exact S.distinct many (fun j k => (eq j).symm.trans (eq k))
  obtain ⟨j,hj⟩ := not_forall.mp eq
  have second := conflict i j hj hi
  have all (k : ι) : (d k).2=a := by
    by_cases same : (d i).1=(d k).1
    · exact conflict j k (by rw [←same];exact Ne.symm hj) second
    · exact conflict i k same hi
  exact S.not_one many (fun j k => (all j).trans (all k).symm)

theorem no_zero (ht : 0<t) (i : ι) : (d i).2 ≠ 0 := by
  apply S.no_colour many _ i
  intro j k unlike hj
  have e : (d k).2=0 ∨ (d k).2=1 ∨ (d k).2=2 := colours _
  rcases e with h|h|h
  · exact h
  · exact False.elim (S.block01 unlike hj h)
  · exact False.elim (S.block20 ht unlike.symm h hj)

theorem no_one (ht : t<1) (i : ι) : (d i).2 ≠ 1 := by
  apply S.no_colour many _ i
  intro j k unlike hj
  have e : (d k).2=0 ∨ (d k).2=1 ∨ (d k).2=2 := colours _
  rcases e with h|h|h
  · exact False.elim (S.block01 unlike.symm h hj)
  · exact h
  · exact False.elim (S.block21 ht unlike.symm h hj)

theorem rectangle {a : Colour} (h : ∀ i, (d i).2=a ∨ (d i).2=2) :
    Rectangle d a := by
  let f : ι → Bool × Bool := fun i => ((d i).1, decide ((d i).2=2))
  have repr (i : ι) : d i = rect a (f i) := by
    apply Prod.ext
    · rfl
    · simp only [rect,f,decide_eq_true_eq]
      rcases h i with u|u <;> split <;> assumption
  have inj : Function.Injective f := by
    intro i j eq
    exact S.injective (by rw [repr i,repr j,eq])
  have size : Fintype.card ι=Fintype.card (Bool × Bool) := by
    have b := Fintype.card_le_of_injective f inj
    simp at b ⊢;omega
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩
  exact ⟨Equiv.ofBijective f bij,repr⟩

theorem classify :
    Fintype.card ι=4 ∧ ((t=0 ∧ Rectangle d 0) ∨ (t=1 ∧ Rectangle d 1)) := by
  have classified : (t=0 ∧ Rectangle d 0) ∨ (t=1 ∧ Rectangle d 1) := by
    rcases S.lower.eq_or_lt with h|h
    · exact .inl ⟨h.symm,S.rectangle many (fun i => by
        have hi := S.no_one many (by linarith) i
        rcases colours (d i).2 with k|k|k
        · exact .inl k
        · contradiction
        · exact .inr k)⟩
    have k := S.no_zero many h
    rcases S.upper.eq_or_lt with u|u
    · exact .inr ⟨u,S.rectangle many (fun i => (colours _).resolve_left (k i))⟩
    have l := S.no_one many u
    exact False.elim (S.not_one many (fun i j => by
      have ki := k i
      have kj := k j
      have li := l i
      have lj := l j
      exact (((colours _).resolve_left ki).resolve_left li).trans
        (((colours _).resolve_left kj).resolve_left lj).symm))
  refine ⟨?_,classified⟩
  rcases classified with ⟨_,e,_⟩|⟨_,e,_⟩ <;> simpa using Fintype.card_congr e
end Star

end Oct.Bridge.Collapse
