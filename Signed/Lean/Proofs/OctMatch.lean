import OctContest
import OctArrange
import BridgeRegular

/-! The small-cardinality argument needs the same signed tree in the
slightly larger interval allowed by the strict cross estimate. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Margin
open Oct.Marked Oct.MST Oct.Smooth Oct.Motion
open Oct.Extremal Oct.Extremal.Numbering Finset Filter
open scoped Classical Topology

variable {V : Type} [DecidableEq V] {D B : Complex V} {s t : Finset (Label D)}
  {x : V → Vec} {m k j : ℕ} {R : ℝ}


open Oct.Arbor (chosen Passage markedHome tags_eq arrange)
namespace Attempt
variable (a : Attempt m j R k)
include a

theorem selected :
  ∀ (T : Mesh (ListAt m k)) (q : ListAt m k → Vec),
    Positive T.faces (dev q) → q (.inl none)=0 → cost T.faces (Index.tags T) q=1 →
    Clear T.faces (Index.tags T) q →
    R < alpha * charge T.faces (Index.tags T) j q →
    ∃ (z : ShapeAt m k) (f : Vec → Vec),
      Lattice.Move f ∧ z.p=f ∘ q ∧ (∑ i, z.l i)=1 ∧ Nonempty (z.Regular T) := by
  have many := a.base.three
  intro T q hp start total clean debt
  have count : 2 ≤ Fintype.card (Fin (m-1)) := by rw [Fintype.card_fin];omega
  have c : Fintype.card (Fin (m-2)) = Fintype.card (Fin (m-1))-1 := by
    rw [Fintype.card_fin,Fintype.card_fin];omega
  let mark := chosen (Fin (m-1)) (Fin (k-m))
  have nt : Nonempty (Fin (m-2)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨t,x,p,r⟩ := Passage.extract hp mark count c clean
  obtain ⟨Tree0,F,s,len,hF,ct,h⟩ := r.weak start clean
  change (∑ e, len e) = cost T.faces (Index.tags T) q at ct
  have e := ct.trans total
  have paid : (∑ e, len e) ≤ (17/20) * plain T.faces (univ.image (markedHome T mark)) (F ∘ q) := by
    rw [e,tags_eq]
    apply le_of_mul_le_mul_left _ a.posR
    rw [mul_one]
    have z := mul_le_mul_of_nonneg_left (bounds T.polygon (Index.tags T) j (F ∘ q)).2 alpha_pos.le
    rw [charge_move hF T.polygon,←mul_assoc] at z
    rw [← mul_assoc,mul_comm R]
    exact debt.le.trans (z.trans
      (mul_le_mul_of_nonneg_right a.room (plain_nn T.polygon _ _)))
  obtain ⟨b,z,d⟩ := h.regular_wide count paid
  obtain ⟨L,coords,w,need⟩ := arrange h b z d
  exact ⟨L,F,hF,coords,w.symm ▸ e,need⟩

theorem sharp :
    ∃ (T U : Mesh (ListAt m m)) (z : ShapeAt m m) (l : ℝ), Sharp j R T U z l := by
  obtain ⟨D,s,o,x,p⟩ := a.exists_peak
  obtain ⟨T,q,w⟩ := canonical p.champion
  have clear : Clear T.faces (Index.tags T) q := fun _ _ _ h => a.uncut w h
  obtain ⟨z,f,hf,ez,el,⟨r⟩⟩ :=
    a.selected T q w.pos w.origin w.unit clear w.strict
  have w' : MarkedPeak m j k R T z.p := by rw [ez]; exact w.move hf
  have size := w'.size
  unfold MarkedPeak at w'
  have many : 2 ≤ Fintype.card (Fin (m-1)) := by have := a.base.three;omega
  obtain ⟨pure,_,ct,U,l,lt,d,bott,side,pU,F⟩ := z.unit_forward T j alpha r w'.pos
    alpha_pos.le many el w'.slack (by
      intro y pos zero sm bill
      have b := w'.best_of (pos.valid T.polygon) zero sm ((Index.bill_eq T y).le.trans bill)
      rw [Index.price_eq,Index.price_eq,← radii_energy,← radii_energy] at b
      exact b)
  have e := w'.labels.symm.trans (ct.trans size)
  subst k
  exact ⟨T,U,z,l,w',⟨r⟩,el,pure,lt,d,bott,side,pU,F⟩

end Attempt
end Oct.Margin
