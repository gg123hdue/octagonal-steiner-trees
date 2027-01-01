import MarkedScreen
import MarkedFlux

/-! Beyond the chain of a fan, a lifted arm of nondecreasing height
cannot re-enter the retained disk. Apply this test in both orientations. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Oct.Lattice Finset Filter
open scoped Topology

variable {V : Type} [DecidableEq V] {T : Mesh V} {p : V → XY}
    {q : V} {x y : T.Pt} {γ : ℝ → T.Pt} {n : XY} {c : ℝ}

theorem Screen.transfer (w : Screen T p q n c) (g : Strand T p x y γ)
    (h : Beyond T p q n c x) (rise : dot n (T.coords p x) ≤ dot n (T.coords p y)) :
    Beyond T p q n c y := by
  have heights (s) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      c < dot n (T.coords p (γ s)) := by
    rw [g.line _ hs]
    change c < Pressure.dot n ((1-s) • T.coords p x + s • T.coords p y)
    rw [Pressure.dot_add',Pressure.dot_smul',Pressure.dot_smul']
    have l : c < Pressure.dot n (T.coords p x) := h.2
    have u : Pressure.dot n (T.coords p x) ≤ Pressure.dot n (T.coords p y) := rise
    linarith only [l,mul_le_mul_of_nonneg_left u hs.1]
  let R := fun s => 0 < (γ s).val q
  let P := fun s t => R s ↔ R t
  have step (s) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      ∀ᶠ t in 𝓝 s, t ∈ Set.Icc (0:ℝ) 1 → (t<s → P t s) ∧ (s<t → P s t) := by
    by_cases k : R s
    · have cont : Continuous (fun z : T.Pt => z.val q) :=
        (continuous_apply q).comp continuous_subtypeVal
      have e : ∀ᶠ t in 𝓝[Set.Icc (0:ℝ) 1] s, R t :=
        ((cont.tendsto _).comp (g.cont _ hs)).eventually (lt_mem_nhds k)
      filter_upwards [eventually_nhdsWithin_iff.mp e] with t l ht
      exact ⟨fun _ => iff_of_true (l ht) k,fun _ => iff_of_true k (l ht)⟩
    let S := {z : T.Pt | z.val ∈ realization (spokes T.faces q)}
    have cl : IsClosed S := (compact_realization _).isClosed.preimage continuous_subtypeVal
    have out : γ s ∉ S := fun a => (heights s hs).not_ge
      (w.level a (le_antisymm (not_lt.mp k) (Mesh.nn _ _)))
    have e := (g.cont _ hs).eventually (cl.isOpen_compl.mem_nhds out)
    filter_upwards [eventually_nhdsWithin_iff.mp e] with t l ht
    have z : ¬ R t := fun a => l ht (in_spokes a)
    exact ⟨fun _ => iff_of_false z k,fun _ => iff_of_false k z⟩
  have all : R 0 ↔ R 1 := close_chain P step (fun _ _ _ _ _ u v => u.trans v)
  unfold R at all
  rw [g.start,g.finish] at all
  exact ⟨all.mp h.1,h.2.trans_le rise⟩

theorem Screen.at_end (w : Screen T p q n c) (g : Strand T p x y γ)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (h : Beyond T p q n c (γ s)) :
    Beyond T p q n c x ∨ Beyond T p q n c y := by
  have height : dot n (T.coords p (γ s)) =
      (1-s)*dot n (T.coords p x)+s*dot n (T.coords p y) := by
    rw [g.line _ hs]
    simp [mix,dot]
    ring
  rcases le_total (dot n (T.coords p x)) (dot n (T.coords p y)) with l|l
  · have z := g.sub hs (b:=1) ⟨zero_le_one,le_rfl⟩
    rw [g.finish] at z
    exact Or.inr (w.transfer z h (by
      linarith only [height,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hs.2)]))
  · have z := g.sub hs (b:=0) ⟨le_rfl,zero_le_one⟩
    rw [g.start] at z
    exact Or.inl (w.transfer z h (by linarith only [height,mul_le_mul_of_nonneg_left l hs.1]))

end Oct.Marked
