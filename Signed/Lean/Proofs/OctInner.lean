import OctArrange

/-! From a weak minimizing limit to a tree admissible for the motion
theorem. The same exclusion of collapsed junctions applies again at
the outer limit. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Arbor
open Oct.Marked Oct.Motion Oct.Extremal Finset
open Oct.Bridge.Rooted (Limit)
open scoped Classical

def Survive : Prop :=
  ∀ {M J V : Type} [DecidableEq V] [Fintype V] [DecidableEq M] [DecidableEq J]
    [Fintype M] [Fintype J] {T : Mesh V} {q : V → Vec}
    {R : Tree M J} {s : ℝ} {l : M ⊕ J → ℝ} {p : Tree.Node M J → T.Pt}
    {home : Option M ↪ Label T.faces},
      Limit R T q home p 0 s l → 2 ≤ Fintype.card M →
      (∑ e, l e) ≤ alpha * plain T.faces (univ.image home) q →
      (∀ e, 0 < l e) ∧ (∀ j, T.Interior (p (some (.inr j)))) ∧
      (∀ e, ∃ γ, T.StraightEdge q (p (R.parent e)) (p (some e)) γ)

variable {m j k : ℕ}

theorem inner (survive : Survive) (many : 3 ≤ m) : Selects m k j := by
  intro T q hp start total clean debt
  have count : 2 ≤ Fintype.card (Fin (m-1)) := by rw [Fintype.card_fin];omega
  have c : Fintype.card (Fin (m-2)) = Fintype.card (Fin (m-1))-1 := by
    rw [Fintype.card_fin,Fintype.card_fin];omega
  let a := chosen (Fin (m-1)) (Fin (k-m))
  have nt : Nonempty (Fin (m-2)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨t,x,p,r⟩ := Passage.extract hp a count c clean
  obtain ⟨R,F,s,len,hF,ct,h⟩ := r.weak start clean
  change (∑ e, len e) = cost T.faces (Index.tags T) q at ct
  have e := ct.trans total
  have paid : (∑ e, len e) ≤ alpha * plain T.faces (univ.image (markedHome T a)) (F ∘ q) := by
    rw [e,tags_eq]
    apply le_of_mul_le_mul_left _ (Smooth.kappa_pos j)
    rw [mul_one,mul_left_comm]
    have z := mul_le_mul_of_nonneg_left (bounds T.polygon (Index.tags T) j (F ∘ q)).2 alpha_pos.le
    rw [charge_move hF T.polygon] at z
    exact debt.le.trans z
  obtain ⟨b,z,d⟩ := survive h count paid
  obtain ⟨L,coords,w,need⟩ := arrange h b z d
  exact ⟨L,F,hF,coords,w.symm ▸ e,need⟩

theorem selection (survive : Survive) (first : Least m) : Inputs m :=
  fun _ => inner survive first.three

end Oct.Arbor
