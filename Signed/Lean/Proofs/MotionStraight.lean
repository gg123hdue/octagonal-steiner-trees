import MotionGeodesic

/-! A positive geodesic with no interior label is straight. Two shortest
arms from the same point with the same developed endpoint cannot separate
before reaching a label. The latter assertion allows coincident developed
labels on different sheets elsewhere. -/

set_option autoImplicit false
noncomputable section
open Filter Oct.Smooth Oct.MST
open scoped Topology
namespace Oct.Motion.Surface

variable {X V : Type} [TopologicalSpace X] {n : ℕ} (s : Surface X V n)

theorem on_extend {x y z w : X} (h : s.On x y z) (k : s.On z y w) :
    s.On x w z ∧ s.On x y w := by
  unfold On at *
  have := s.tri x z w
  have := s.tri x w y
  constructor <;> linarith

theorem on_closed (x y : X) : IsClosed {z | s.On x y z} := by
  have hc : Continuous (fun z => s.d z y) := by
    simp_rw [s.sym _ y]
    exact s.continuous y
  exact isClosed_eq ((s.continuous x).add hc) continuous_const

theorem clear_if_active {i j : V}
    (h : bottle (fun a b => s.d (s.label a) (s.label b)) i j = s.d (s.label i) (s.label j)) :
    s.Clear (s.label i) (s.label j) := by
  intro k hk
  by_contra! hn
  exact no_third_label (bottle_tri _) (fun a b => bottle_edge (s.nonneg (s.label a) (s.label b)))
    h (s.pos hn.1.symm) (s.pos hn.2) hk.symm

variable [CompactSpace X]

theorem straight_of_clear {x y : X} (hxy : x ≠ y) (hc : s.Clear x y) : s.Straight x y := by
  let K := {z | s.On x y z} ∩ {z | s.Straight x z}
  have closed : IsClosed K :=
    (s.on_closed x y).inter
      (isClosed_eq ((G_cont n).comp (continuous_const.sub s.develops)) (s.continuous x))
  obtain ⟨z,hz,hon,hs⟩ := s.seed x y hxy
  have hzK : z ∈ K := ⟨hon,hs⟩
  obtain ⟨m,⟨hm,st⟩,best⟩ :=
    closed.isCompact.exists_isMaxOn ⟨z,hzK⟩ (s.continuous x).continuousOn
  change s.On x y m at hm
  change s.Straight x m at st
  by_cases he : m = y
  · exact he ▸ st
  have hmx : 0 < s.d m x := by rw [s.sym]; exact hz.trans_le (best hzK)
  have inter : s.Interior m := by
    intro i hi
    rcases hc i (hi ▸ hm) with k | k
    · exact hmx.ne ((s.zero _ _).mpr (hi.trans k)).symm
    · exact he (hi.trans k)
  obtain ⟨r,hr,chart⟩ := s.chart m inter
  obtain ⟨t,ht,hu,hk,_⟩ := small_scale (a := s.d m y) (b := 0) hr
  obtain ⟨w,ha,hb⟩ := s.split m y t ht hu
  have hw : s.On m y w := by unfold On; rw [ha,hb]; ring
  obtain ⟨a,b⟩ := s.on_extend hm hw
  have hp := (mul_pos ht (s.pos he)).trans_eq ha.symm
  have smw : s.Straight m w := chart _ _ (by rwa [s.diag]) (ha.trans_lt hk)
  have k := s.join inter hmx hp (s.rev st) smw a
  have hle : s.d x w ≤ s.d x m := best (show w ∈ K from ⟨b,k⟩)
  unfold On at a
  linarith

theorem coalesce {m x y : X} (a : s.Straight m x) (b : s.Straight m y)
    (hpx : s.p x = s.p y) (hs : ∀ z, s.On m x z → z ≠ x → s.Interior z) : x = y := by
  have de : s.d m x = s.d m y := by rw [← a, ← b, hpx]
  let K := {z | s.On m x z} ∩ {z | s.On m y z}
  have closed : IsClosed K := (s.on_closed m x).inter (s.on_closed m y)
  have km : m ∈ K := by
    constructor <;> change s.On _ _ _ <;> unfold On <;> rw [s.diag, zero_add]
  obtain ⟨p,⟨hp,hq⟩,best⟩ :=
    closed.isCompact.exists_isMaxOn ⟨m,km⟩ (s.continuous m).continuousOn
  change s.On m x p at hp
  change s.On m y p at hq
  have hh : s.d p x = s.d p y := by unfold On at hp hq; linarith
  by_cases hpe : p = x
  · exact hpe.symm.trans ((s.zero _ _).mp (hh.symm.trans ((s.zero _ _).mpr hpe)))
  have hpos := s.pos hpe
  obtain ⟨r,hr,chart⟩ := s.chart p (hs p hp hpe)
  obtain ⟨t,ht,hu,u,v⟩ := small_scale (a := s.d p x) (b := s.d p y) hr
  obtain ⟨a₁,hu₁,hu₂⟩ := s.split p x t ht hu
  obtain ⟨b₁,hv₁,hv₂⟩ := s.split p y t ht hu
  have ha := s.subpoint (s.substraight a hp).2 hpos ht hu hu₁ hu₂
  have hb := s.subpoint (s.substraight b hq).2 (hpos.trans_eq hh) ht hu hv₁ hv₂
  have he : s.p a₁ = s.p b₁ := by rw [hpx] at ha; exact sub_left_inj.mp (ha.trans hb.symm)
  have heq := chart a₁ b₁ (hu₁.trans_lt u) (hv₁.trans_lt v)
  rw [he, sub_self, G_zero] at heq
  have eq : a₁ = b₁ := (s.zero _ _).mp heq.symm
  obtain ⟨ha₁,ha₂⟩ := s.on_extend hp (show s.On p x a₁ by unfold On; rw [hu₁,hu₂]; ring)
  have hb₂ := (s.on_extend hq (show s.On p y b₁ by unfold On; rw [hv₁,hv₂]; ring)).2
  have hle : s.d m a₁ ≤ s.d m p := best (show a₁ ∈ K from ⟨ha₂, eq.symm ▸ hb₂⟩)
  unfold On at ha₁
  linarith [mul_pos ht hpos]

end Oct.Motion.Surface
