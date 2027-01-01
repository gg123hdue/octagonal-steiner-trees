import MarkedTransfer
import BridgeFixedLive

/-! Signed directions exclude the removed region, including zero arms. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Oct.Lattice Filter
open scoped Topology

variable {M J V : Type} [DecidableEq V] {T : Mesh V} {p : V → XY} {A : Tree M J}
    {q a b z : V} {m : Option M ↪ V} {t c d : ℝ} {l : M ⊕ J → ℝ} {n : XY}
    {f : Tree.Node M J → T.Pt}

theorem signed_step (h : Fixed A T m p t l f) (n : XY) (e : M ⊕ J) :
    dot n (T.coords p (f (some e))) - dot n (T.coords p (f (A.parent e))) =
    l e * slope A t n e := by
  rw [←dot_sub,h.diff]
  change dot n ((A.sgn e * l e) • ray t (A.colour e)) = _
  rw [dot_scale,slope]
  ring

variable [Finite V] [Fintype M] [Fintype J]

theorem Screen.avoids (w : Screen T p q n c) (h : Fixed A T m p t l f)
    (hp : Positive T.faces (Mesh.placement p)) (lo : 0 ≤ t) (hi : t ≤ 1)
    (nn : ∀ e, 0 ≤ l e) (no : ∀ i, m i ≠ q) :
    ∀ i, ¬ Beyond T p q n c (f i) := by
  have miss (i) : ¬ Beyond T p q n c (T.atLabel (m i)) := by
    intro u
    have k : 0 < dirac (m i) q := u.1
    simp [dirac,(no i).symm] at k
  apply slope_exclusion (A:=A) (n:=n) lo hi (fun i => Beyond T p q n c (f i))
  · rw [h.root];exact miss _
  · intro j;rw [h.mark];exact miss _
  · intro e beyond k
    exact w.transfer (h.visible hp e).choose_spec beyond
      (sub_nonneg.mp ((mul_nonneg (nn e) k).trans_eq (signed_step h n e).symm))
  · intro e beyond k
    exact w.transfer (h.visible hp e).choose_spec.reverse beyond
      (sub_nonpos.mp ((signed_step h n e).trans_le (mul_nonpos_of_nonneg_of_nonpos (nn e) k)))

theorem fan_avoids (fan : Fan (Mesh.placement p) q (spokes T.faces q) a b z d)
    (s : Sector (vertices T.faces) (Mesh.placement p) q)
    (h : Fixed A T m p t l f)
    (hp : Positive T.faces (Mesh.placement p)) (lo : 0 ≤ t) (hi : t ≤ 1)
    (nn : ∀ e, 0 ≤ l e) (no : ∀ i, m i ≠ q) :
    (∀ i, (f i).val q = 0) ∧
    (∀ e γ, Strand T p (f (A.parent e)) (f (some e)) γ →
      ∀ r ∈ Set.Icc (0:ℝ) 1, (γ r).val q = 0) := by
  constructor
  · intro i
    by_contra k
    obtain ⟨_,_,w,b⟩ := fan_screen fan s (lt_of_le_of_ne (Mesh.nn _ _) (Ne.symm k))
    exact w.avoids h hp lo hi nn no i b
  · intro e γ g r hr
    by_contra k
    obtain ⟨_,_,w,b⟩ := fan_screen fan s (lt_of_le_of_ne (Mesh.nn _ _) (Ne.symm k))
    exact (w.at_end g hr b).elim (w.avoids h hp lo hi nn no _) (w.avoids h hp lo hi nn no _)

end Oct.Marked
