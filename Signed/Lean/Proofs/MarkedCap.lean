import MarkedRows

/-! Pointwise convergence on the closed segment suffices. The
intrinsic chord identities supply continuity of the limit. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Filter
open scoped Topology

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {x y z : T.Pt} {a b γ : ℝ → T.Pt} {t r s : ℝ} {f : ℝ → ℝ → T.Pt}
  {ι : Type*} {l : Filter ι} [l.NeBot]

theorem closed_strand (hp : Positive T.faces (Mesh.placement p))
    {X Y : ι → T.Pt} {u : ι → ℝ → T.Pt}
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (e : ∀ᶠ i in l, Strand T p (X i) (Y i) (u i))
    (k : ∀ s ∈ Set.Icc (0:ℝ) 1, Tendsto (fun i => u i s) l (𝓝 (γ s))) :
    Strand T p x y γ := by
  have line (s) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      T.coords p (γ s) = mix s (T.coords p x) (T.coords p y) := by
    have a := (T.coords_cont p).continuousAt.tendsto.comp hx
    have b := (T.coords_cont p).continuousAt.tendsto.comp hy
    have u := ((T.coords_cont p).tendsto _).comp (k s hs)
    exact tendsto_nhds_unique (u.congr' (e.mono fun _ q => q.line _ hs))
      ((a.const_smul (1-s)).add (b.const_smul s))
  refine ⟨tendsto_nhds_unique ((k 0 ⟨le_rfl,zero_le_one⟩).congr' (e.mono fun _ q => q.start)) hx,
    tendsto_nhds_unique ((k 1 ⟨zero_le_one,le_rfl⟩).congr' (e.mono fun _ q => q.finish)) hy,
    T.line_cont hp line ?_,line⟩
  intro s hs t ht
  have a : Sight T p (γ s) (γ t) := by
    apply (sight_closed hp).mem_of_tendsto ((k s hs).prodMk_nhds (k t ht))
    exact e.mono fun _ q => ⟨_,q.sub hs ht⟩
  exact a.choose_spec.exact_cost

/-- The parameter square traverses each radius from the apex and
each base from the first prescribed side to the second one. -/
structure TriLift (T : Mesh V) (p : V → XY) (z : T.Pt) (a b : ℝ → T.Pt)
    (r : ℝ) (F : ℝ → ℝ → T.Pt) : Prop where
  scale : r ∈ Set.Ioc (0:ℝ) 1
  base : ∀ t ∈ Set.Icc (0:ℝ) 1, Strand T p (a (r*t)) (b (r*t)) (F t)
  leg : ∀ s ∈ Set.Icc (0:ℝ) 1, Strand T p z (F 1 s) (fun t => F t s)

namespace Rows

theorem finish (h : Rows T p z x y a b r f) :
    ∃ F, TriLift T p z a b r F := by
  classical
  let L := Ultrafilter.of (𝓝[<] r)
  let l : Filter ℝ := L
  have : l.NeBot := Ultrafilter.neBot _
  have short : l ≤ 𝓝[<] r := Ultrafilter.of_le _
  have limit : Tendsto id l (𝓝 r) := short.trans nhdsWithin_le_nhds
  have inside : ∀ᶠ k in l, k ∈ Set.Ico (0:ℝ) r := by
    filter_upwards [limit.eventually (lt_mem_nhds h.scale.1),
      (show ∀ᶠ k in l, k<r from ((show ∀ᶠ k in 𝓝[<] r, k<r from self_mem_nhdsWithin).filter_mono short))] with k lo hi
    exact ⟨(show 0<k from lo).le,hi⟩
  have mem : Tendsto id l (𝓝[Set.Icc (0:ℝ) 1] r) :=
    tendsto_nhdsWithin_iff.mpr ⟨limit,inside.mono fun _ k => ⟨k.1,k.2.le.trans h.scale.2⟩⟩
  have hr : r ∈ Set.Icc (0:ℝ) 1 := ⟨h.scale.1.le,h.scale.2⟩
  obtain ⟨γ,_,top⟩ := compact_pick (a:=f) (l:=L) isCompact_univ
    (Eventually.of_forall fun _ => Set.mem_univ _)
  have g : Strand T p (a r) (b r) γ :=
    closed_strand h.data.hp ((h.data.u.cont r hr).tendsto.comp mem)
      ((h.data.v.cont r hr).tendsto.comp mem)
      (u:=f) (inside.mono fun _ k => h.row _ k) (fun s _ => tendsto_pi_nhds.mp top s)
  let F (t s : ℝ) := if t=1 then γ s else f (r*t) s
  have sub {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (ne : t≠1) :
      r*t ∈ Set.Ico (0:ℝ) r :=
    ⟨mul_nonneg h.scale.1.le ht.1,mul_lt_of_lt_one_right h.scale.1 (lt_of_le_of_ne ht.2 ne)⟩
  refine ⟨F,h.scale,?_,?_⟩
  · intro t ht
    by_cases e : t=1
    · subst t
      simpa [F] using g
    simpa [F,e] using h.row _ (sub ht e)
  · intro s hs
    have v : Tendsto (fun k => f k s) l (𝓝 (F 1 s)) := by
      simpa [F] using (tendsto_pi_nhds.mp top s)
    apply closed_strand h.data.hp tendsto_const_nhds v (u:=fun k t => f (k*t) s)
      (inside.mono fun k hk => h.ray hk hs)
    intro t ht
    by_cases e : t=1
    · subst t
      simpa using v
    have m : Tendsto (fun k => k*t) l (𝓝[Set.Ico (0:ℝ) r] (r*t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨limit.mul_const t,inside.mono fun _ k =>
        ⟨mul_nonneg k.1 ht.1,(mul_le_of_le_one_right k.1 ht.2).trans_lt k.2⟩⟩
    simpa [F,e,Function.comp_def] using ((h.along hs _ (sub ht e)).tendsto.comp m)

end Rows
end Oct.Marked
