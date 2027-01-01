import MotionSpokeAvoid

/-! Every sufficiently short nontrivial initial subsegment of a model
arm sees the far endpoint of an active contact. The original arm may
lie on any sheet. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Smooth Oct.Lattice Filter
open scoped Topology
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V}
    {p : V → XY} {z x : V} {H : Form} {B : T.Pt}

theorem nearby_labels (hp : Positive T.faces (Mesh.placement p))
    (active : bottle (Tilt.base T p) z x = Tilt.base T p z x) :
    ∃ r : ℝ, 0 < r ∧ ∀ U, T.rho 0 p (T.atLabel z) U < r →
      ∀ i, T.between 0 p U (T.atLabel x) (T.atLabel i) → i = z ∨ i = x := by
  let S := T.surface 0 p hp
  let Z := T.atLabel z
  let X := T.atLabel x
  have gap : ∀ᶠ r : ℝ in 𝓝 (0:ℝ), ∀ i, i ≠ z → i ≠ x →
      2*r + S.d Z X < S.d Z (T.atLabel i) + S.d (T.atLabel i) X := by
    apply eventually_all.mpr
    intro i
    by_cases iz : i = z
    · exact Eventually.of_forall fun _ h => (h iz).elim
    by_cases ix : i = x
    · exact Eventually.of_forall fun _ _ h => (h ix).elim
    have free := active_clear hp active
    have strict : S.d Z X < S.d Z (T.atLabel i) + S.d (T.atLabel i) X := by
      apply lt_of_le_of_ne (S.tri _ _ _)
      intro eq
      rcases free i eq.symm with e|e
      · exact iz (T.at_inj e)
      · exact ix (T.at_inj e)
    have cont : Continuous (fun r : ℝ => 2*r + S.d Z X) := by fun_prop
    exact (cont.continuousAt.eventually_lt continuousAt_const
      (by simpa using strict : 2*(0:ℝ) + S.d Z X < S.d Z (T.atLabel i) + S.d (T.atLabel i) X)).mono
      fun _ h _ _ => h
  have pos : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,pr,all⟩ := (pos.and (gap.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r,pr,?_⟩
  intro U small i hi
  by_contra! bad
  change S.d Z U < r at small
  change S.d U (T.atLabel i) + S.d (T.atLabel i) X = S.d U X at hi
  linarith only [small,hi,S.tri Z U (T.atLabel i),S.tri U Z X,S.sym U Z,all i bad.1 bad.2]

theorem near_sight (hp : Positive T.faces (Mesh.placement p)) (ne : z ≠ x)
    (active : bottle (Tilt.base T p) z x = Tilt.base T p z x)
    (arm : Sight T p (T.atLabel z) B) (start : 0 < H (vec p z B))
    (path : Above T p z H B (T.atLabel x)) :
    ∃ r : ℝ, 0 < r ∧ ∀ U, T.rho 0 p (T.atLabel z) U < r →
      T.between 0 p (T.atLabel z) B U → Sight T p U (T.atLabel x) := by
  let S := T.surface 0 p hp
  have chord := active_sight hp active
  obtain ⟨r,pr,all⟩ := nearby_labels hp active
  refine ⟨r,pr,?_⟩
  intro U small pos
  by_cases uz : T.atLabel z = U
  · exact uz ▸ chord
  by_cases ux : U = T.atLabel x
  · subst U
    rw [Sight,sub_self,G_zero]
    exact (T.rho_zero _ _ hp _ _).mpr rfl
  apply Eq.symm
  apply S.straight_of_clear ux
  intro i hi
  rcases all U small i hi with eq|eq
  · subst i
    exact (avoid hp (T.at_inj.ne ne) start path arm chord pos uz hi).elim
  · exact Or.inr (congrArg T.atLabel eq)

theorem positive_short (hp : Positive T.faces (Oct.Extremal.dev p))
    (z x : V) (B : T.Pt) (H : Form)
    (nz : 0 < N (p x - p z))
    (fee : Tilt.base T p x z = N (p x - p z))
    (level : bottle (Tilt.base T p) x z = N (p x - p z))
    (arm : Sight T p (T.atLabel z) B) (start : 0 < H (vec p z B))
    (path : Above T p z H B (T.atLabel x)) :
    Sight T p (T.atLabel z) (T.atLabel x) ∧
      ∃ U, Sight T p (T.atLabel z) U ∧ Sight T p U B ∧ Sight T p U (T.atLabel x) ∧
        ∃ f ∈ Set.Ioc (0:ℝ) 1, T.coords p U = mix f (p z) (T.coords p B) := by
  let S := T.surface 0 p hp
  have ne : z ≠ x := fun e => by simp [e,N] at nz
  have active : bottle (Tilt.base T p) z x = Tilt.base T p z x := by
    rw [bottle_symm (Tilt.base_symm T p),Tilt.base_symm T p z x,level,fee]
  obtain ⟨r,pr,near⟩ := near_sight hp ne active arm start path
  have nb : T.atLabel z ≠ B := fun e => by simp [← e] at start
  have d := S.pos nb
  obtain ⟨f,lo,hi,small,_⟩ := Surface.small_scale (a:=S.d (T.atLabel z) B) (b:=0) pr
  obtain ⟨U,left,right⟩ := S.split (T.atLabel z) B f lo hi
  have pos : S.On (T.atLabel z) B U := by unfold Surface.On; rw [left,right]; ring
  obtain ⟨a,b⟩ := S.substraight (Eq.symm arm) pos
  refine ⟨active_sight hp active,U,Eq.symm a,Eq.symm b,near U (left.trans_lt small) pos,
    f,⟨lo,hi.le⟩,?_⟩
  have eq := S.subpoint (Eq.symm arm) d lo hi left right
  change T.coords p U - T.coords p (T.atLabel z) =
    f • (T.coords p B - T.coords p (T.atLabel z)) at eq
  rw [T.at_coords] at eq
  rw [← sub_add_cancel (T.coords p U) (p z),eq]
  unfold mix
  module

end Oct.Motion.Spoke
