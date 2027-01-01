import MarkedSight

/-! Straight visibility near a compact lifted segment. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Filter
open scoped Topology

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {x y : T.Pt} {t : ℝ} {γ : ℝ → T.Pt}

theorem view_endpoints (hp : Positive T.faces (Mesh.placement p))
    (h : T.StraightEdge p x y γ)
    (l : ∀ i, x ≠ T.atLabel i) (r : ∀ i, y ≠ T.atLabel i) : View T p x y := by
  have free (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : ∀ i, γ u ≠ T.atLabel i := by
    rcases hu.1.eq_or_lt with a|a
    · rw [←a,h.start]
      exact l
    rcases hu.2.eq_or_lt with b|b
    · rw [b,h.finish]
      exact r
    exact (h.clear u ⟨a,b⟩).1
  let P := fun s t : ℝ => View T p (γ s) (γ t)
  have step (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      ∀ᶠ t in 𝓝 s, t ∈ Set.Icc (0:ℝ) 1 → (t < s → P t s) ∧ (s < t → P s t) := by
    obtain ⟨U,hu,W,hw,f⟩ := mem_nhds_prod_iff.mp (local_view hp (free s hs))
    obtain ⟨A,au,op,m⟩ := mem_nhds_iff.mp (inter_mem hu hw)
    filter_upwards [eventually_nhdsWithin_iff.mp ((h.cont s hs).eventually (op.mem_nhds m))]
      with t k ht
    have each {a b} (u : a ∈ A) (v : b ∈ A) : View T p a b :=
      mem_nhds_prod_iff.mpr ⟨U,mem_of_superset (op.mem_nhds u) (fun _ q => (au q).1),
        W,mem_of_superset (op.mem_nhds v) (fun _ q => (au q).2),f⟩
    exact ⟨fun _ => each (k ht) m,fun _ => each m (k ht)⟩
  have join (s t : ℝ) (a : 0<s) (b : s<t) (d : t≤1) (left : P 0 s)
      (right : P s t) : P 0 t := by
    have pos := a.trans b
    refine View.join hp left right (h.clear s ⟨a,b.trans_le d⟩)
      (t:=s/t) ⟨(div_pos a pos).le, (div_lt_one pos).mpr b |>.le⟩ ?_
    rw [h.start,h.line _ ⟨a.le,b.le.trans d⟩,h.line _ ⟨pos.le,d⟩]
    have eq : s/t*t=s := div_mul_cancel₀ _ pos.ne'
    unfold mix
    rw [smul_add,smul_smul,smul_smul,eq,mul_sub,mul_one,eq]
    module
  simpa only [P,h.start,h.finish] using close_chain P step join

end Oct.Marked
