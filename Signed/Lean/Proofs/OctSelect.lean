import OctLimit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-! One common limit for finitely many combinatorial choices
and arbitrarily many bounded geometric coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Oct
open Filter Topology Metric

def tail : Ultrafilter ℕ := Ultrafilter.of atTop
def commonLimit : Filter ℕ := tail
instance : commonLimit.NeBot := Ultrafilter.neBot _
theorem along_le : commonLimit ≤ atTop := Ultrafilter.of_le _
theorem along_id : Tendsto id commonLimit atTop := tendsto_id.mono_left along_le

theorem select_finite {α : Type*} [Finite α] {P : ℕ → α → Prop}
    (h : ∀ᶠ i in commonLimit, ∃ a, P i a) : ∃ a, ∀ᶠ i in commonLimit, P i a := by
  obtain ⟨a,ha⟩ := frequently_exists.mp h.frequently
  exact ⟨a, (Ultrafilter.frequently_iff_eventually (f:=tail)).mp ha⟩

theorem freeze {α : Type*} [Finite α] (a : ℕ → α) :
    ∃ b, ∀ᶠ i in commonLimit, a i = b :=
  select_finite (Eventually.of_forall fun _ => ⟨_,rfl⟩)

theorem select_compact {α : Type*} [TopologicalSpace α] {s : Set α} {a : ℕ → α}
    (hs : IsCompact s) (ha : ∀ᶠ i in commonLimit, a i ∈ s) :
    ∃ b ∈ s, Tendsto a commonLimit (𝓝 b) := by
  have he : (↑(Ultrafilter.map a tail) : Filter α) ≤ 𝓟 s := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact ha
  obtain ⟨b,hb,e⟩ := hs.ultrafilter_le_nhds _ he
  rw [Ultrafilter.coe_map] at e
  exact ⟨b,hb,e⟩

theorem bounded_limit {α : Type*} [NormedAddCommGroup α] [ProperSpace α] {a : ℕ → α}
    {R : ℝ} (ha : ∀ᶠ i in commonLimit, ‖a i‖ ≤ R) :
    ∃ b, Tendsto a commonLimit (𝓝 b) := by
  obtain ⟨b,_,hb⟩ := select_compact (a:=a) (isCompact_closedBall 0 R)
    (by simpa only [mem_closedBall_zero_iff] using ha)
  exact ⟨b,hb⟩

namespace Select
open Oct.Pressure Oct.Smooth
variable {x y z f g h : ℕ → Vec}

theorem SUnit.select (hu : ∀ i, SUnit i (x i) (f i)) :
    ∃ X F, Tendsto x commonLimit (𝓝 X) ∧ Tendsto f commonLimit (𝓝 F) := by
  obtain ⟨X,hx⟩ := bounded_limit (a:=x) (Eventually.of_forall fun i => (hu i).box.1)
  have hk : ∀ᶠ i in commonLimit, kappa i < 2 :=
    (kappa_one.mono_left along_le).eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨F,hf⟩ := bounded_limit (a:=f)
    (hk.mono fun i hi => (hu i).box.2.trans hi.le)
  exact ⟨X,F,hx,hf⟩

theorem SStar.selection (hu : ∀ i, SStar i (x i) (y i) (z i) (f i) (g i) (h i)) :
    ∃ X Y Z, Tendsto x commonLimit (𝓝 X) ∧ Tendsto y commonLimit (𝓝 Y) ∧
      Tendsto z commonLimit (𝓝 Z) ∧ InFrame X Y Z := by
  obtain ⟨X,F,hx,hf⟩ := SUnit.select (fun i => (hu i).fst)
  obtain ⟨Y,G,hy,hg⟩ := SUnit.select (fun i => (hu i).snd)
  obtain ⟨Z,H,hz,hh⟩ := SUnit.select (fun i => (hu i).trd)
  have s := SStar.limits along_id hx hy hz hf hg hh hu
  exact ⟨X,Y,Z,hx,hy,hz,s.frame⟩

end Select
end Oct
