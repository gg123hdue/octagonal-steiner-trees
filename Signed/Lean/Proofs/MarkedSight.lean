import MarkedFirstLabel

/-!
The intrinsic smooth metric detects whether two points see each other by
a lifted straight segment. This criterion works also at coincident endpoints.
Visibility persists under simultaneous perturbation of both endpoints if
the open segment is interior and both endpoints are nonlabels.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Oct.Smooth Filter
open scoped Topology

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {x y z : T.Pt} {t : ℝ}

def Sight (T : Mesh V) (p : V → XY) (x y : T.Pt) : Prop :=
  ∃ γ, Strand T p x y γ

theorem Sight.iff_straight (hp : Positive T.faces (Mesh.placement p)) :
    Sight T p x y ↔ (T.surface 0 p hp).Straight x y := by
  constructor
  · rintro ⟨γ,h⟩
    rw [Surface.Straight]
    exact (Rounded.G_sub_comm _ _ _).trans (strand_cost h 0).symm
  · intro h
    by_cases e : x=y
    · subst y
      exact ⟨fun _ => x,rfl,rfl,continuousOn_const,fun _ _ => by unfold mix; module⟩
    obtain ⟨γ,k⟩ := chord_exists _ ((T.surface 0 p hp).pos e) h
    exact ⟨γ,k.start,k.finish,k.cont,k.line⟩

theorem sight_closed (hp : Positive T.faces (Mesh.placement p)) :
    IsClosed {a : T.Pt × T.Pt | Sight T p a.1 a.2} := by
  simp only [Sight.iff_straight hp]
  exact isClosed_eq ((G_cont 0).comp
    (((T.coords_cont p).comp continuous_fst).sub ((T.coords_cont p).comp continuous_snd)))
    (Extremal.sm_cont T.polygon p 0)

theorem Sight.join (hp : Positive T.faces (Mesh.placement p))
    (a : Sight T p x z) (b : Sight T p z y) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (line : T.coords p z = mix t (T.coords p x) (T.coords p y)) : Sight T p x y := by
  have l := (Sight.iff_straight hp).mp a
  have r := (Sight.iff_straight hp).mp b
  change G 0 (T.coords p x - T.coords p z) = T.rho 0 p x z at l
  change G 0 (T.coords p z - T.coords p y) = T.rho 0 p z y at r
  apply (Sight.iff_straight hp).mpr
  refine le_antisymm (T.rho_lower 0 p x y) ((T.triangle 0 p x z y).trans ?_)
  rw [←l,←r,line]
  change _ ≤ G 0 (T.coords p x - T.coords p y)
  generalize T.coords p x = X
  generalize T.coords p y = Y
  rw [show X - mix t X Y = t • (X-Y) by unfold mix;module,
    show mix t X Y - Y = (1-t) • (X-Y) by unfold mix;module,
    G_smul,G_smul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact le_of_eq (by ring)

def View (T : Mesh V) (p : V → XY) (x y : T.Pt) : Prop :=
  ∀ᶠ v in 𝓝 (x,y), Sight T p v.1 v.2

theorem local_view (hp : Positive T.faces (Mesh.placement p))
    (hx : ∀ i, x ≠ T.atLabel i) : View T p x x := by
  obtain ⟨r,pos,w⟩ := T.chart 0 p hp x hx
  have close : ∀ᶠ y in 𝓝 x, T.rho 0 p x y < r :=
    ((T.rho_cont 0 p x).tendsto x).eventually
      (gt_mem_nhds (by rw [(T.rho_zero 0 p hp x x).mpr rfl];exact pos))
  filter_upwards [(continuous_fst.tendsto (x,x)).eventually close,
    (continuous_snd.tendsto (x,x)).eventually close] with y a b
  exact (Sight.iff_straight hp).mpr (w _ _ a b)

theorem View.join (hp : Positive T.faces (Mesh.placement p))
    (a : View T p x z) (b : View T p z y) (inside : T.Interior z)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (line : T.coords p z = mix t (T.coords p x) (T.coords p y)) : View T p x y := by
  obtain ⟨U,hu,L,hl,f⟩ := mem_nhds_prod_iff.mp a
  obtain ⟨R,hr,W,hw,g⟩ := mem_nhds_prod_iff.mp b
  have mid := T.fiber_open p hp inside hl R hr
  rw [line] at mid
  have c : Continuous (fun v : T.Pt × T.Pt => mix t (T.coords p v.1) (T.coords p v.2)) := by
    unfold mix
    exact ((continuous_const (y:=1-t)).smul ((T.coords_cont p).comp continuous_fst)).add
      ((continuous_const (y:=t)).smul ((T.coords_cont p).comp continuous_snd))
  filter_upwards [((continuous_fst.tendsto (x,y)).eventually hu),
    ((continuous_snd.tendsto (x,y)).eventually hw),(c.tendsto (x,y)).eventually mid]
    with v h₀ h₁ hm
  obtain ⟨u,⟨l,r⟩,eq⟩ := hm
  exact Sight.join hp (z:=u) (@f (v.1,u) ⟨h₀,l⟩) (@g (u,v.2) ⟨r,h₁⟩) ht eq

end Oct.Marked
