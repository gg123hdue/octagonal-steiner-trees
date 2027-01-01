import MarkedBoundaryLimit

/-! The first boundary hit of a lifted open ray starting inside the disk. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Filter
open scoped Topology

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {x y : T.Pt} {γ : ℝ → T.Pt} {t : ℝ}

theorem open_interior (T : Mesh V) : IsOpen {z | T.Interior z} := by
  apply isOpen_iff_mem_nhds.mpr
  intro m hm
  change T.Interior m at hm
  change ∀ᶠ z in 𝓝 m, T.Interior z
  apply Eventually.and
  · apply eventually_all.mpr
    intro i
    exact isClosed_singleton.isOpen_compl.mem_nhds (hm.1 i)
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ne : i=j
    · exact Eventually.of_forall fun _ k => (k ne).elim
    by_cases s : Number.Side T.faces i j
    · have z : IsClosed {z : T.Pt | z.val ∈ simplex {i,j}} :=
        (closed_simplex _).preimage continuous_subtypeVal
      have a : ∀ᶠ z in 𝓝 m, z.val ∉ simplex {i,j} :=
        z.isOpen_compl.mem_nhds (hm.2 i j ne s)
      exact a.mono fun _ h _ _ => h
    exact Eventually.of_forall fun _ _ f => (s f).elim

theorem first_label (h : Strand T p x y γ) (hp : Positive T.faces (Mesh.placement p))
    (start : T.Interior x) (ht : t ∈ Set.Ioo (0:ℝ) 1) (out : ¬ T.Interior (γ t)) :
    ∃ r ∈ Set.Ioc (0:ℝ) t, (∃ i, γ r = T.atLabel i) ∧
      ∀ s ∈ Set.Ico (0:ℝ) r, T.Interior (γ s) := by
  let B := Set.Icc (0:ℝ) t ∩ γ ⁻¹' {z | T.Interior z}ᶜ
  have c : IsClosed B :=
    (h.cont.mono (Set.Icc_subset_Icc le_rfl ht.2.le)).preimage_isClosed_of_isClosed
      isClosed_Icc (open_interior T).isClosed_compl
  have k : IsCompact B := isCompact_Icc.of_isClosed_subset c Set.inter_subset_left
  obtain ⟨r,⟨a,b⟩,min⟩ := k.exists_isMinOn ⟨t,⟨ht.1.le,le_rfl⟩,out⟩ continuous_id.continuousOn
  have lo : 0 < r := lt_of_le_of_ne a.1 fun e => b (by rw [←e,h.start]; exact start)
  have prior (s) (hs : s ∈ Set.Ico (0:ℝ) r) : T.Interior (γ s) := by
    by_contra e
    exact hs.2.not_ge (min (show s ∈ B from ⟨⟨hs.1,hs.2.le.trans a.2⟩,e⟩))
  exact ⟨r,⟨lo,a.2⟩,first_contact h hp ⟨lo,a.2.trans_lt ht.2⟩ b lo
    (fun s hs => prior s ⟨hs.1.le,hs.2⟩),prior⟩

end Oct.Marked
