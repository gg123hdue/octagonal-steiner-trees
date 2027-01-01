import MarkedChord
import Mathlib.Topology.Connected.Basic

/-!
A continuous chord touching a fixed supporting level at an interior
parameter has constant height. If the local equality set is prescribed,
the entire chord belongs to that set. The argument allows a whole
interval of tangency and includes both closed endpoints.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Filter Set
open scoped Topology

theorem affine_top {a b m t : ℝ} (top : (1-t)*a+t*b=m)
    (k : ∀ᶠ u in 𝓝 t, (1-u)*a+u*b ≤ m) : a=b := by
  have l : ∀ᶠ u in 𝓝[<] t, (1-u)*a+u*b ≤ m := k.filter_mono nhdsWithin_le_nhds
  have r : ∀ᶠ u in 𝓝[>] t, (1-u)*a+u*b ≤ m := k.filter_mono nhdsWithin_le_nhds
  obtain ⟨u,w,lt⟩ := (l.and self_mem_nhdsWithin).exists
  obtain ⟨v,q,gt⟩ := (r.and self_mem_nhdsWithin).exists
  rcases lt_trichotomy a b with h|h|h
  · linarith only [top,q,mul_pos (sub_pos.mpr (show t<v from gt)) (sub_pos.mpr h)]
  · exact h
  · linarith only [top,w,mul_pos (sub_pos.mpr (show u<t from lt)) (sub_pos.mpr h)]

theorem contact_propagates {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {W : Set X}
    {F : X → ℝ} {a b c t : ℝ}
    (cont : ContinuousOn γ (Icc (0:ℝ) 1)) (closed : IsClosed W)
    (line : ∀ u ∈ Icc (0:ℝ) 1, F (γ u) = (1-u)*a+u*b)
    (ht : t ∈ Ioo (0:ℝ) 1) (hit : γ t ∈ W)
    (level : ∀ x ∈ W, F x=c)
    (loc : ∀ u ∈ Ioo (0:ℝ) 1, γ u ∈ W →
      ∀ᶠ y in 𝓝 (γ u), F y ≤ c ∧ (F y = c → y ∈ W)) :
    ∀ u ∈ Icc (0:ℝ) 1, γ u ∈ W := by
  have atU {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : ContinuousAt γ u :=
    (cont u ⟨hu.1.le,hu.2.le⟩).continuousAt (Icc_mem_nhds hu.1 hu.2)
  have atT := (line t ⟨ht.1.le,ht.2.le⟩).symm.trans (level _ hit)
  have eq : a=b := by
    apply affine_top atT
    filter_upwards [(atU ht).eventually (loc t ht hit),Icc_mem_nhds ht.1 ht.2] with u k h
    rw [← line u h]
    exact k.1
  have constant (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : F (γ u) = c := by
    rw [line u hu]
    rw [eq] at atT ⊢
    linarith
  let U := Ioo (0:ℝ) 1 ∩ γ ⁻¹' W
  let K := Icc (0:ℝ) 1 ∩ γ ⁻¹' W
  have op : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨hu,k⟩
    filter_upwards [Ioo_mem_nhds hu.1 hu.2,(atU hu).eventually (loc u hu k)] with v hv g
    exact ⟨hv,g.2 (constant v ⟨hv.1.le,hv.2.le⟩)⟩
  have cl : IsClosed K := cont.preimage_isClosed_of_isClosed isClosed_Icc closed
  have sub : U ⊆ K := fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,h.2⟩
  have all : Ioo (0:ℝ) 1 ⊆ U :=
    isPreconnected_Ioo.subset_of_closure_inter_subset op ⟨t,ht,ht,hit⟩
      (fun _ k => ⟨k.2,(closure_minimal sub cl k.1).2⟩)
  have full := closure_minimal (all.trans sub) cl
  rw [closure_Ioo zero_ne_one] at full
  exact fun _ hu => (full hu).2

end Oct.Marked
