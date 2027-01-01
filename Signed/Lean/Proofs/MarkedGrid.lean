import MarkedCap

/-! The lifted parameter square is continuous even on its final row. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Oct.Lattice Filter
open scoped Topology

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {z : T.Pt} {a b : ℝ → T.Pt} {t r s : ℝ} {F : ℝ → ℝ → T.Pt}

def Square : Set (ℝ × ℝ) := (Set.Icc (0:ℝ) 1) ×ˢ (Set.Icc (0:ℝ) 1)

def cone (z x y : XY) (t s : ℝ) := mix t z (mix s x y)

namespace TriLift

omit [Finite V] in
theorem top (h : TriLift T p z a b r F) : Strand T p (a r) (b r) (F 1) := by
  simpa only [mul_one] using h.base 1 ⟨zero_le_one,le_rfl⟩

omit [Finite V] in
theorem coords (h : TriLift T p z a b r F) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : T.coords p (F t s) =
    cone (T.coords p z) (T.coords p (a r)) (T.coords p (b r)) t s := by
  have e : T.coords p (F t s) = mix t (T.coords p z) (T.coords p (F 1 s)) :=
    (h.leg _ hs).line _ ht
  rw [e,h.top.line _ hs]
  rfl

theorem cont (h : TriLift T p z a b r F) (hp : Positive T.faces (Mesh.placement p)) :
    ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) Square := by
  rintro ⟨t,s⟩ ⟨ht,hs⟩
  let c := cone (T.coords p z) (T.coords p (a r)) (T.coords p (b r))
  let g := fun u : ℝ × ℝ => N (c t s-c u.1 s) + N (c u.1 s-c u.1 u.2)
  have cg : Continuous g := by unfold g c cone N mix;fun_prop
  have eq : g (t,s) = 0 := by simp [g]
  apply T.oct_tendsto hp
  have q : Tendsto g (𝓝[Square] (t,s)) (𝓝 0) := by
    rw [←eq]
    exact (cg.tendsto _).mono_left nhdsWithin_le_nhds
  apply squeeze_zero' (Eventually.of_forall (fun _ => (T.polygon.joined _ _ _).nonneg)) _ q
  filter_upwards [self_mem_nhdsWithin] with u hu
  have l := h.leg _ hs
  have m := h.base _ hu.1
  have left : T.oct p (F t s) (F u.1 s) =
      N (T.coords p (F t s) - T.coords p (F u.1 s)) := (l.sub ht hu.1).exact_cost
  have right := (m.sub hs hu.2).exact_cost
  refine (T.oct_triangle p (F t s) (F u.1 s) (F u.1 u.2)).trans ?_
  rw [left,right,h.coords ht hs,h.coords hu.1 hs,h.coords hu.1 hu.2]

end TriLift
end Oct.Marked
