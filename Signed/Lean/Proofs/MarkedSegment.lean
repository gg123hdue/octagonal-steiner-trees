import MarkedCarrier
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Compact

/-!
A straight arc in a finite closed triangulation can be traversed by a finite
itinerary. The proof picks the furthest reachable right endpoint among a
finite set, so no finiteness of transverse crossings is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Filter Topology

theorem across_interval {J : Type*} [Fintype J] (C : J → Set ℝ)
    (closed : ∀ j, IsClosed (C j))
    (cover : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ j, t ∈ C j)
    (P : ℝ → Prop) (start : P 0)
    (step : ∀ t u : ℝ, 0 ≤ t → t < u → u ≤ 1 →
      ∀ j, t ∈ C j → u ∈ C j → P t → P u) : P 1 := by
  classical
  let B : J → Set ℝ := fun j => Set.Icc (0:ℝ) 1 ∩ C j
  let A := insert (0:ℝ) (Finset.univ.image fun j => sSup (B j))
  let K := A.filter fun t => t ∈ Set.Icc (0:ℝ) 1 ∧ P t
  have hz : 0 ∈ K := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _,⟨le_rfl,zero_le_one⟩,start⟩
  obtain ⟨t,ht,best⟩ := K.exists_max_image id ⟨0,hz⟩
  obtain ⟨_,⟨lo,hi⟩,pt⟩ := Finset.mem_filter.mp ht
  rcases hi.eq_or_lt with he | lt
  · exact he ▸ pt
  have near : ∀ᶠ u in 𝓝 t, ∀ j, u ∈ C j → t ∈ C j := by
    apply eventually_all.mpr
    intro j
    by_cases h : t ∈ C j
    · exact Eventually.of_forall fun _ _ => h
    · exact (show ∀ᶠ u in 𝓝 t, u ∈ (C j)ᶜ from
        (closed j).isOpen_compl.mem_nhds h).mono fun _ hn hm => (hn hm).elim
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨u,tu,up⟩ := exists_between (lt_min lt (lt_add_of_pos_right t hε))
  have ub : u ∈ Metric.ball t ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr tu)]
    linarith [lt_of_lt_of_le up (min_le_right (1:ℝ) (t+ε))]
  have hu : u ∈ Set.Icc (0:ℝ) 1 :=
    ⟨lo.trans tu.le,up.le.trans (min_le_left _ _)⟩
  obtain ⟨j,hj⟩ := cover u hu
  have tj : t ∈ C j := ball ub j hj
  have compact : IsCompact (B j) := isCompact_Icc.inter_right (closed j)
  have uj : u ∈ B j := ⟨hu,hj⟩
  have endj : sSup (B j) ∈ B j := compact.sSup_mem ⟨u,uj⟩
  have more : t < sSup (B j) := tu.trans_le (le_csSup compact.bddAbove uj)
  have proof := step _ _ lo more endj.1.2 j tj endj.2 pt
  have member : sSup (B j) ∈ K := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)),endj.1,proof⟩
  exact (not_le.mpr more (best _ member)).elim

def line (x y : Plane) (t : ℝ) : Plane := ⟨x.pt + t • (y.pt - x.pt)⟩

@[simp] theorem line_zero (x y : Plane) : line x y 0 = x := by
  apply Plane.ext
  simp [line]

@[simp] theorem line_one (x y : Plane) : line x y 1 = y := by
  apply Plane.ext
  dsimp [line]
  rw [one_smul,add_comm,sub_add_cancel]

theorem continuous_line (x y : Plane) : Continuous (line x y) :=
  continuous_plane_mk.comp (continuous_const.add (continuous_id.smul continuous_const))

theorem line_dist (x y : Plane) (t u : ℝ) :
    dist (line x y t) (line x y u) = |t-u| * dist x y := by
  rw [Plane.dist_def,dist_comm x y,Plane.dist_def]
  dsimp only [line]
  rw [add_sub_add_left_eq_sub,← sub_smul,Lattice.N_smul]

theorem line_add (x y : Plane) {t u : ℝ} (ht : 0 ≤ t) (tu : t < u) :
    dist x (line x y t) + dist (line x y t) (line x y u) = dist x (line x y u) := by
  have h (s : ℝ) (hs : 0 ≤ s) : dist x (line x y s) = s * dist x y := by
    have h0 := line_dist x y 0 s
    rwa [line_zero,zero_sub,abs_neg,abs_of_nonneg hs] at h0
  rw [h _ ht,h _ (ht.trans tu.le),line_dist,abs_of_neg (sub_neg.mpr tu)]
  ring

end Oct.Marked
