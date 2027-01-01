import OctLatticeContacts

/-!
The pressure relation from arbitrary infinitesimal motions gives every loaded star.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Finset
namespace Rim
variable {ι : Type*} {E : ι → ι → Prop} {v : ι} {p : ι → ℝ × ℝ}
    {c : Chart E p v} (R : Rim c) {D y : ι → ι → ℝ} {b : ℝ}
    {g : ι × ι → ℝ × ℝ}

/-- Any distinct unit contact incident to the given mark occurs once in
its star. The full graph is indexed by ι, never by the developed image. -/
structure Complete (D : ι → ι → ℝ) : Prop where
  index : ∀ j, ∃ i, 1 ≤ i ∧ i ≤ R.m ∧ R.key i = j
  distinct : ∀ i, 1 ≤ i → i ≤ R.m → ((R.star i).map R.key).Nodup
  covers : ∀ i, 1 ≤ i → i ≤ R.m → ∀ j, R.key i ≠ j → D (R.key i) j = 1 →
    j ∈ (R.star i).map R.key

theorem Complete.unit {R : Rim c} (h : R.Complete D) (i j : ι)
    (hn : i ≠ j) (hd : D i j = 1) : N (p j-p i) = 1 := by
  obtain ⟨a,lo,hi,rfl⟩ := h.index i
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (h.covers a lo hi j hn hd)
  exact c.unit (R.edge a b hb)

variable [DecidableEq ι] [Fintype ι]

def reflected (c : Chart E p v) (g : ι × ι → ℝ × ℝ) (i j : ι) :=
  reflect c.reversed (g (i,j))

theorem local_sum (h : R.Complete D) (hy : Pressure.Forest D b y)
    (hb : b ≤ (7+r)/10) (g : ι × ι → ℝ × ℝ)
    (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ R.m) :
    ((R.star i).map (R.term (charges hy hb) (reflected c g) i)).sum =
      reflect c.reversed (∑ j, y (R.key i) j • g (R.key i,j)) := by
  let W := ((R.star i).map R.key).toFinset
  have he : (∑ j ∈ W, y (R.key i) j • g (R.key i,j)) =
      ∑ j, y (R.key i) j • g (R.key i,j) := by
    apply sum_subset (subset_univ W)
    intro j _ hj
    have hh : y (R.key i) j = 0 := by
      by_contra hn
      obtain ⟨hne,hd⟩ := hy.support _ _ hn
      exact hj (List.mem_toFinset.mpr (h.covers i lo hi j hne hd))
    rw [hh,zero_smul]
  rw [← he,reflect_sum]
  unfold W
  rw [List.sum_toFinset _ (h.distinct i lo hi),List.map_map]
  unfold term
  simp only [Function.comp_def,charges_eq,reflected,reflect_smul]

variable {J X H : Type*} [Fintype H] [DecidableEq H] [DecidableEq X]
    {m : ι → X} {A : Pressure.Arms X H} {x : X → ℝ × ℝ}
    (P : Pressure.Pure A m x J)

theorem from_pressure (mark : ∀ i, p i = x (m i))
    (enter : R.Entrance P) (h : R.Complete D) (hc : Pressure.Contact m x D g)
    (hy : Pressure.Forest D b y) (hb : b ≤ (7+r)/10) {t : ℝ}
    (eqn : ∀ i, (Bridge.support r t (P.dir i)).val = ∑ j, y i j • g (i,j)) :
    R.Loads (charges hy hb) (R.routes P enter) (reflected c g)
      (swapPhase c.reversed t) := by
  constructor
  · intro i _ _ j _ hn
    rw [charges_eq] at hn
    obtain ⟨hne,hd⟩ := hy.support _ _ hn
    have hs : Supports (x (m (R.key j)) - x (m (R.key i))) (g (R.key i, R.key j)) :=
      (hc.tight (R.key i, R.key j) hne hd).2
    rw [point,point,Chart.pos,Chart.pos,← reflect_sub,sub_sub_sub_cancel_right,mark,mark]
    exact hs.reflected c.reversed
  · intro i lo hi
    rw [R.local_sum h hy hb g i lo hi,← eqn,Pressure.Pure.dir,reflect_support]
    rfl

/-- No real force, pressure matrix, or integer angle is supplied.
The returned mesh keeps the original keys, cyclic stars and weights. -/
theorem from_local [Fintype X] (hr : 4 ≤ c.run)
    (mark : ∀ i, p i = x (m i)) (enter : R.Entrance P) (h : R.Complete D)
    (local_min : Pressure.Local A m x D b) (sep : ∀ i j, i ≠ j → 1 ≤ D i j)
    (hm : Function.Injective m)
    (hs : ∀ i j, D i j = D j i)
    (hpos : 0 < b) (hb : b ≤ (7+r)/10) (cost : A.cost x = Pressure.aim ι b) :
    ∃ (t : ℝ) (w : ι → ι → ℝ) (G : Bridge.Geometry r t c.run),
      Bridge.Parameters r c.s t c.run ∧ Pressure.Forest D b w ∧
      G.M.m = R.m ∧ G.M.star = R.star ∧ G.middle = R.middle ∧
      (∀ i, G.M.label i = c.label (R.key i)) ∧
      (∀ i j, G.M.w i j = 40*w (R.key i) (R.key j)) ∧
      (∀ i, G.dir i = direction (leafSign P (R.key i))
        (swapIndex c.reversed (P.colour (R.key i)))) ∧
      (∀ i, G.front i = offset G.M i c.run (Bridge.nextAt R.m i) (enter.a i)
        (G.dir i) (enter.pre i).length) := by
  obtain ⟨g,hc,hg⟩ := contacts (m:=m) (x:=x) sep (by
    intro i j hn hd
    rw [← mark,← mark]
    exact h.unit i j hn hd)
  obtain ⟨t,w,ht,hw,he⟩ := P.pressure local_min hc hm hg hs hpos cost
  have H := R.from_pressure P mark enter h hc hw hb he
  refine ⟨_,w,R.geometry _ _ hr H,c.params (swapPhase_bounds ht _),hw,rfl,rfl,rfl,
    fun _ => rfl,?_,fun _ => rfl,fun _ => rfl⟩
  exact fun i j => congrArg ((40:ℝ)*·) (charges_eq hw hb (R.key i) (R.key j))

end Rim

end
end Oct.Lattice
