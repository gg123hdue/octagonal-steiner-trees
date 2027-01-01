import MotionArm
import MotionFreeze

/-! Limit theorem for developed trees. All curve values and node labels
live in a single compact space endowed with the product topology.
There is no uniform limit or strict positivity of the lengths in the input. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Filter
open scoped Topology
namespace Oct.Motion

theorem compact_pick {ι X : Type*} [TopologicalSpace X] {s : Set X} {a : ι → X}
    {l : Ultrafilter ι} (hs : IsCompact s)
    (ha : ∀ᶠ i in (l : Filter ι), a i ∈ s) :
    ∃ b ∈ s, Tendsto a (l : Filter ι) (𝓝 b) := by
  have he : (↑(Ultrafilter.map a l) : Filter X) ≤ 𝓟 s := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact ha
  obtain ⟨b,hb,e⟩ := hs.ultrafilter_le_nhds _ he
  rw [Ultrafilter.coe_map] at e
  exact ⟨b,hb,e⟩

namespace Tree

variable {M J W : Type} [DecidableEq W] {U : Mesh W} {home : Option M ↪ Label U.faces}
    {p : W → XY} {t : ℝ} {len : M ⊕ J → ℝ} {T : Tree M J}

abbrev Scene (M J : Type) (U : Mesh W) :=
  (Node M J → U.Pt) × (M ⊕ J → ℝ → U.Pt)

structure Fits (T : Tree M J) (U : Mesh W) (home : Option M ↪ Label U.faces)
    (p : W → XY) (t : ℝ) (len : M ⊕ J → ℝ) (w : Scene M J U) : Prop where
  mark : ∀ i : Option M, w.1 (i.map Sum.inl) = asPoint U.faces (home i)
  developed : ∀ i, U.coords p (w.1 i) = T.nodePoint t len i
  arms : ∀ e, U.Arm p (w.1 (T.parent e)) (w.1 (some e)) (w.2 e)

variable {w : Scene M J U}

def Fits.drawing (f : T.Fits U home p t len w) (hp : Positive U.faces (Mesh.placement p)) :
    T.Drawing U home p 0 t len where
  lift := w.1
  mark := f.mark
  developed i := (f.developed i).trans (zero_add _).symm
  straight e := ⟨w.2 e,(f.arms e).start,(f.arms e).finish,(f.arms e).cont hp,(f.arms e).line⟩

theorem Fits.rename {R : Tree M J} (f : T.Fits U home p t len w) (c : T.code = R.code) :
    R.Fits U home p t len w :=
  ⟨f.mark,fun i => (f.developed i).trans (node_eq c _ _ i),
    fun e => by rw [← parent_eq c]; exact f.arms e⟩

variable [Fintype M] [Fintype J] [Fintype W] {ι : Type*}
    {q : ι → W → XY} {a : ι → M ⊕ J → ℝ} {r : ι → ℝ}

set_option maxHeartbeats 600000 in
theorem Fits.limits {l : Filter ι} [l.NeBot] {z : ι → Scene M J U}
    (hp : Tendsto q l (𝓝 p)) (hr : Tendsto r l (𝓝 t)) (ha : Tendsto a l (𝓝 len))
    (hz : Tendsto z l (𝓝 w)) (ok : ∀ᶠ i in l, T.Fits U home (q i) (r i) (a i) (z i)) :
    T.Fits U home p t len w := by
  have site (j : Node M J) := tendsto_pi_nhds.mp hz.fst_nhds j
  refine ⟨?_,?_,?_⟩
  · intro i
    exact tendsto_nhds_unique ((site _).congr' (ok.mono fun j h => h.mark i)) tendsto_const_nhds
  · intro i
    have dev := (T.node_cont i).tendsto (len,t)
    have eq : (fun j => U.coords (q j) ((z j).1 i)) =ᶠ[l] (fun j => T.nodePoint (r j) (a j) i) :=
      ok.mono fun j h => h.developed i
    have v := dev.comp (ha.prodMk_nhds hr)
    exact tendsto_nhds_unique ((U.coords_limit hp (site i)).congr' eq) v
  · intro e
    exact Mesh.Arm.limits hp (site _) (site _) (tendsto_pi_nhds.mp hz.snd_nhds e)
      (ok.mono fun i h => h.arms e)

theorem drawing_compact {l : Ultrafilter ι} (hp : Positive U.faces (Mesh.placement p))
    (hq : Tendsto q (l : Filter ι) (𝓝 p)) (hr : Tendsto r (l : Filter ι) (𝓝 t))
    (ha : Tendsto a (l : Filter ι) (𝓝 len))
    (ok : ∀ᶠ i in (l : Filter ι), ∃ z, T.Fits U home (q i) (r i) (a i) z) :
    Nonempty (T.Drawing U home p 0 t len) := by
  classical
  let x := asPoint U.faces (home none)
  let d : Scene M J U := (fun _ => x,fun _ _ => x)
  have h (i : ι) : ∃ z, (∃ y, T.Fits U home (q i) (r i) (a i) y) →
      T.Fits U home (q i) (r i) (a i) z := by
    by_cases e : ∃ z, T.Fits U home (q i) (r i) (a i) z
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    exact ⟨d,fun g => (e g).elim⟩
  choose z hz using h
  obtain ⟨w,_,hw⟩ := compact_pick (a:=z) (l:=l) isCompact_univ
    (Eventually.of_forall (fun i => Set.mem_univ _))
  exact ⟨(Fits.limits hq hr ha hw (ok.mono fun i e => hz i e)).drawing hp⟩

end Tree
end Oct.Motion
