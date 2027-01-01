import MotionFixed
import MotionTiltChoice

/-! Retiling preserves the *same* signed tree, with every parameter
unchanged. The domain with lifts projected away is compact. Thus a
limit of retilings needs no limiting homeomorphism and retains every
intrinsic label distance. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Bridge.Rooted Filter
open scoped Topology
namespace Oct.Motion.Tilt

variable {V M J : Type} [DecidableEq V] [Fintype V]
  {T U : Mesh V} {p : V → XY}

theorem same_base (F : T.Retile U p) : base U p = base T p := by
  funext i j
  simpa only [base,F.label] using F.oct (T.atLabel i) (T.atLabel j)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {q : ι → V → XY}

theorem same_base_limit (hq : Tendsto q l (𝓝 p))
    (tiles : ∀ᶠ i in l, Nonempty (T.Retile U (q i))) : base U p = base T p := by
  funext a b
  have ut : Tendsto (fun i => base U (q i) a b) l (𝓝 (base U p a b)) :=
    U.oct_limit hq tendsto_const_nhds tendsto_const_nhds
  have tt : Tendsto (fun i => base T (q i) a b) l (𝓝 (base T p a b)) :=
    T.oct_limit hq tendsto_const_nhds tendsto_const_nhds
  apply tendsto_nhds_unique _ tt
  refine ut.congr' ?_
  filter_upwards [tiles] with i F
  exact congrFun (congrFun (same_base F.some) a) b

variable [Fintype M] [Fintype J]
  {A : Tree M J} {a : Option M ↪ V} {t : ℝ} {r : M ⊕ J → ℝ}
  {Y : Tree.Node M J → T.Pt}

theorem transport (h : Frozen A T a p t r Y) (F : T.Retile U p)
    (pos : Positive U.faces (Mesh.placement p)) :
    Frozen A U a p t r (F.homeo ∘ Y) := by
  refine ⟨⟨?_,?_,?_,?_⟩,h.lo,h.hi,h.nonneg,h.one,pos.valid U.polygon,h.cap⟩
  · exact (congrArg F.homeo h.root).trans (F.label _)
  · exact fun m => (congrArg F.homeo (h.mark m)).trans (F.label _)
  · exact fun v => (F.coords _).trans (h.coords v)
  · exact fun e => (F.rho 0 _ _).trans (h.chord e)

def params (A : Tree M J) (T : Mesh V) (a : Option M ↪ V) :
    Set ((V → XY) × Tree.Parameters M J) :=
  {w | ∃ Y, Frozen A T a w.1 w.2.2 w.2.1 Y}

theorem params_compact (A : Tree M J) (T : Mesh V) (a : Option M ↪ V) :
    IsCompact (params A T a) := by
  have e : params A T a =
      (fun w : FixedState M J T => (w.1,w.2.1)) '' states A T a := by
    ext w
    constructor
    · rintro ⟨Y,h⟩
      exact ⟨(w.1,(w.2.1,w.2.2),Y),h,rfl⟩
    · rintro ⟨⟨_,_,Y⟩,h,rfl⟩
      exact ⟨Y,h⟩
  rw [e]
  exact (states_compact A T a).image (continuous_fst.prodMk continuous_snd.fst)

theorem transport_limit {z : ι → FixedState M J T} {w : FixedState M J T}
    (hz : Tendsto z l (𝓝 w)) (ok : ∀ᶠ i in l, z i ∈ states A T a)
    (tiles : ∀ᶠ i in l, Nonempty (T.Retile U (z i).1))
    (pos : ∀ᶠ i in l, Positive U.faces (Mesh.placement (z i).1)) :
    ∃ Y, Frozen A U a w.1 w.2.1.2 w.2.1.1 Y := by
  have h := hz.fst_nhds.prodMk_nhds hz.snd_nhds.fst_nhds
  apply (params_compact A U a).isClosed.mem_of_tendsto h
  filter_upwards [ok,tiles,pos] with i hi F hp
  exact ⟨_,transport hi F.some hp⟩

end Oct.Motion.Tilt
