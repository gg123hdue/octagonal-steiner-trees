import MarkedPinClosed

/-!
The two open radii may run along exposed sides. The starting wedge
is witnessed by small lifted transverse segments. For an apex
away from the labels these segments exist automatically.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Filter
open scoped Topology

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {x y z : T.Pt} {a b : ℝ → T.Pt} {t r : ℝ}

def Starts (T : Mesh V) (p : V → XY) (a b : ℝ → T.Pt) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), Sight T p (a t) (b t)

structure RadialData (T : Mesh V) (p : V → XY) (z x y : T.Pt) (a b : ℝ → T.Pt) : Prop where
  hp : Positive T.faces (Mesh.placement p)
  u : Strand T p z x a
  v : Strand T p z y b
  area : Lattice.det (T.coords p x - T.coords p z) (T.coords p y - T.coords p z) ≠ 0
  left : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ i, a t ≠ T.atLabel i
  right : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ i, b t ≠ T.atLabel i
  start : Starts T p a b

omit [Finite V] in
theorem approaching_zero (u : Strand T p z x a) : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 z) := by
  rw [←u.start]
  refine (u.cont 0 ⟨le_rfl,zero_le_one⟩).mono_left ?_
  apply nhdsWithin_le_of_mem
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), t<1 from
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)] with t lo hi
  exact ⟨(show 0<t from lo).le,hi.le⟩

theorem starts_chart (hp : Positive T.faces (Mesh.placement p)) (u : Strand T p z x a)
    (v : Strand T p z y b) (free : ∀ i, z ≠ T.atLabel i) : Starts T p a b :=
  ((approaching_zero u).prodMk_nhds (approaching_zero v)).eventually (local_view hp free)

theorem off_base {X Y Z : XY} (ne : Lattice.det (X-Z) (Y-Z) ≠ 0) (ht : 0<t) :
    Z ≠ mix r (mix t Z X) (mix t Z Y) := by
  intro eq
  have q : t • ((1-r) • (X-Z) + r • (Y-Z)) = (0:XY) := by
    rw [show t • ((1-r) • (X-Z) + r • (Y-Z)) =
      mix r (mix t Z X) (mix t Z Y)-Z by unfold mix;module,←eq,sub_self]
  have l := (smul_eq_zero.mp q).resolve_left ht.ne'
  generalize X-Z=A, Y-Z=B at ne l
  have a := congrArg Prod.fst l
  have b := congrArg Prod.snd l
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_zero,Prod.snd_zero] at a b
  have k : r*Lattice.det A B = 0 := by
    unfold Lattice.det
    linear_combination A.1*b - A.2*a
  have e := (mul_eq_zero.mp k).resolve_right ne
  simp [e] at l
  exact ne (by rw [l];simp [Lattice.det])

theorem no_pin_same (hp : Positive T.faces (Mesh.placement p)) (ne : z≠x) :
    ¬ Pin T p z z r x := by
  rintro ⟨⟨_,g⟩,eq⟩
  apply ne
  apply (T.polygon.dist_zero hp z x).mp
  change T.oct p z x = _
  rw [g.exact_cost,eq,show mix r (T.coords p z) (T.coords p z) = T.coords p z by
    unfold mix;module,sub_self,Lattice.N_zero]

theorem RadialData.bare (h : RadialData T p z x y a b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Bare T p (a t) (b t) := by
  apply eventually_all.mpr
  intro i
  by_cases e : z=T.atLabel i
  · have near : ∀ᶠ t in 𝓝[>] (0:ℝ), t<1 :=
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [near,self_mem_nhdsWithin] with t hi lo r _ k
    have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨(show 0<t from lo).le,hi.le⟩
    have q := k.2
    rw [←e,h.u.line _ ht,h.v.line _ ht] at q
    exact off_base h.area lo q
  exact ((approaching_zero h.u).prodMk_nhds (approaching_zero h.v)).eventually
    (no_pin_near h.hp (fun _ _ => no_pin_same h.hp e))

end Oct.Marked
