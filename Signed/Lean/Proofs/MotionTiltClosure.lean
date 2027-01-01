import MotionTiltRigid
import MotionTiltRetile
import BridgeFixedCompletion
import OctFlipNear

/-! A weak flip sequence transfers limits of actual embedded trees.
Apply the homeomorphism only on positive approximations. Then project
away the lift in the target compact set. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Bridge.Rooted Filter
open Oct.Extremal (dev)
open scoped Topology
namespace Oct.Motion.Tilt

variable {V M J : Type} [DecidableEq V] [Fintype V] [Fintype M] [Fintype J]
    {T U : Mesh V} {A : Tree M J} {a : Option M ↪ V} {w : FixedState M J T}

theorem transfer_diagram (hw : w ∈ diagrams A T a)
    (F : T.Retile U w.1) (pos : Positive U.faces (dev w.1)) :
    (w.1,w.2.1,F.homeo ∘ w.2.2) ∈ diagrams A U a := by
  obtain ⟨entry,live,γ,emb,straight⟩ := hw
  have body : Live A U w.1 w.2.1.1 (F.homeo ∘ w.2.2) :=
    ⟨pos,live.full,fun j => F.interior live.pos pos (live.inner j),
      fun e => ⟨F.homeo ∘ γ e,F.straight live.pos pos (straight e)⟩⟩
  refine ⟨transport entry F pos,body,(fun e => F.homeo ∘ γ e),?_,
    fun e => F.straight live.pos pos (straight e)⟩
  exact ⟨F.homeo.injective.comp emb.nodes,
    fun e t ht i => F.homeo.injective.ne (emb.free e t ht i),
    fun e f ne r s hr hs => F.homeo.injective.ne (emb.disjoint e f ne r s hr hs)⟩

def project (T : Mesh V) (v : FixedState M J T) := (v.1,v.2.1)

omit [Fintype V] [Fintype M] [Fintype J] in
theorem project_cont (T : Mesh V) : Continuous (project (M:=M) (J:=J) T) :=
  continuous_fst.prodMk continuous_snd.fst

theorem nearby_completion (r : FlipRun w.1 T.faces U.faces) :
    ∀ᶠ x in 𝓝 w, x ∈ completion A T a → Thread T.faces U.faces x.1 ∧
      ∃ y ∈ completion A U a, y.1 = x.1 ∧ y.2.1 = x.2.1 := by
  let P := project U '' completion A U a
  have closed : IsClosed P :=
    ((completion_compact A U a).image (project_cont U)).isClosed
  have all := (continuous_fst.tendsto w).eventually r.stable
  have near : ∀ᶠ x in 𝓝 w, x ∈ diagrams A T a → project T x ∈ P := by
    filter_upwards [all] with x stable hx
    obtain ⟨_,go,back⟩ := stable hx.1.valid
    obtain ⟨pos,rev⟩ := back hx.2.1.pos
    obtain ⟨F⟩ := thread_retile hx.2.1.pos pos go rev
    exact ⟨_,diagrams_completion (transfer_diagram hx F pos),rfl⟩
  filter_upwards [all,near.eventually_nhds] with x stable nx hx
  refine ⟨(stable (completion_states hx).valid).2.1,?_⟩
  have : (𝓝[diagrams A T a] x).NeBot := completion_approach hx
  have inside : project T x ∈ P := closed.mem_of_tendsto
    ((project_cont T).continuousWithinAt (x:=x) (s:=diagrams A T a)).tendsto
    (eventually_nhdsWithin_iff.mpr nx)
  obtain ⟨y,hy,e⟩ := inside
  exact ⟨y,hy,congrArg Prod.fst e,congrArg Prod.snd e⟩

end Oct.Motion.Tilt
