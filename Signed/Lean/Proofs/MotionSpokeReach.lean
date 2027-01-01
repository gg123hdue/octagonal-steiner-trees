import MotionSpokeFan

/-! If two rays and every spoke between them belong to a common
closed half-plane with the first ray strictly inside, a sufficiently
small chord lifts across the whole fan. The proof includes endpoints
on a spoke and the case of a vanishing form on the terminal ray. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.Smooth
namespace Oct.Motion.Spoke.Order.Panel

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V} {z : V}
    {p : V → XY} {o : Order T z} (F G : o.Panel) {X : T.Pt} {H : Form}

def Safe (H : Form) (p : V → XY) : Prop :=
  ∀ h, T.shares z h → o.r F.b ≤ o.r h → o.r h ≤ o.r G.a → 0 ≤ H (p h - p z)

theorem reach (hp : Positive T.faces (Mesh.placement p))
    (hx : X ∈ panel T.faces F.f) (hx' : 0 < X.val F.a) (hu : 0 < H (vec p z X)) :
    ∀ (G : o.Panel), o.r F.b ≤ o.r G.b → F.Safe G H p →
    ∀ Y ∈ panel T.faces G.f, 0 ≤ H (vec p z Y) →
    Visible p z X Y ∧ (Y = T.atLabel G.b → 0 < det (vec p z X) (p G.b - p z) * G.turn p) := by
  intro G
  induction G using (measure (fun G : o.Panel => o.r G.b)).wf.induction with
  | h G ih =>
    intro e safe Y hy hv
    rcases e.eq_or_lt with eq|lt
    · have same := F.same G eq
      rw [same] at hx
      refine ⟨immediate p G.centre hx hy,fun _ => G.start_sign hp hx ?_⟩
      have sub : F.a = G.a := by
        apply o.one
        apply le_antisymm
        · exact le_of_not_gt fun bad => G.skip F.starts bad (F.lt.trans_eq eq)
        · exact le_of_not_gt fun bad => F.skip G.starts bad (G.lt.trans_eq eq.symm)
      rwa [← sub]
    obtain ⟨P,pr,pf⟩ := F.previous G lt
    have pg : o.r P.b < o.r G.b := pr ▸ G.lt
    have prev := ih P pg pf (fun i hi lo up => safe i hi lo
      (up.trans (P.lt.le.trans_eq (congrArg o.r pr))))
    rcases (Mesh.nn Y G.b).eq_or_lt with ez|pos
    · have inside := Mesh.supported_panel (G.terminal_ray hy ez.symm) P.centre (pr ▸ P.last)
      refine ⟨(prev Y inside hv).1,?_⟩
      intro eq
      rw [eq] at ez
      simp [Mesh.atLabel,asPoint,dirac] at ez
    have hw := safe P.b P.ends pf (congrArg o.r pr).le
    obtain ⟨first,sign⟩ := prev (T.atLabel P.b) (dirac_mem P.last)
      (by rw [vec_label]; exact hw)
    have dir := relay (sign rfl) (P.coherent G hp pr)
    have rise : det (p P.b - p z) (vec p z Y) = Y.val G.b * G.turn p := by
      rw [pr]
      exact G.higher hy p
    have stable : 0 < det (vec p z X) (p P.b - p z) * det (p P.b - p z) (vec p z Y) := by
      rw [rise,mul_left_comm]
      exact mul_pos pos dir
    obtain ⟨new,a,b,ha,hb,eq⟩ := step hu hw hv stable
    have last : T.atLabel P.b ∈ panel T.faces G.f := dirac_mem (pr.symm ▸ G.first)
    refine ⟨first.join (immediate p G.centre last hy) G.centre last ha hb
      (by rw [vec_label]; exact eq),?_⟩
    intro same
    rw [same,vec_label,pr] at new
    exact new

theorem hidden {Y : T.Pt} (hp : Positive T.faces (Mesh.placement p))
    (hx : X ∈ panel T.faces F.f) (hy : Y ∈ panel T.faces G.f) (e : o.r F.b ≤ o.r G.b)
    (hu : 0 < H (vec p z X)) (hv : 0 ≤ H (vec p z Y))
    (hide : ¬ Visible p z X Y) :
    ∃ (P : o.Panel), X ∈ panel T.faces P.f ∧
      ∃ h, T.shares z h ∧ o.r P.b ≤ o.r h ∧ o.r h ≤ o.r G.a ∧ H (p h - p z) < 0 := by
  have nz : X ≠ T.atLabel z := by
    intro eq
    simp [eq] at hu
  obtain ⟨P,hP,hx',ep⟩ : ∃ P : o.Panel, X ∈ panel T.faces P.f ∧ 0 < X.val P.a ∧
      o.r P.b ≤ o.r G.b := by
    rcases F.suitable G e hx nz with eq|pos|r
    · rw [eq] at hx
      exact (hide (immediate p G.centre hx hy)).elim
    · exact ⟨F,hx,pos,e⟩
    · exact r
  refine ⟨P,hP,?_⟩
  by_contra! bad
  exact hide (P.reach hp hP hx' hu G ep bad Y hy hv).1

end Oct.Motion.Spoke.Order.Panel
