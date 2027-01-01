import OctLatticeGauge

/-!
The winding correction holds through arbitrary seam sequences.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset

namespace Wind
variable {V : Type} {D : Complex V}
    {p q : V → Vec} {a b : Finset V} {x y : Vec}

/-- Between the two listed directions, either we remain in one face,
move through a seam to the next, or merely relabel the seam itself. -/
inductive Step (D : Complex V) (p : V → Vec) : Finset V → Vec → Finset V → Vec → Prop where
  | face {a : Finset V} {x y : Vec} (hx : x ≠ 0) (hy : y ≠ 0) : Step D p a x a y
  | seam {a b : Finset V} {i j : V} {x y : Vec}
      (ha : a ∈ D) (hb : b ∈ D) (ia : i ∈ a) (ja : j ∈ a) (ib : i ∈ b) (jb : j ∈ b)
      (hx : 0 < det (p j-p i) x) (hy : 0 < det (p j-p i) y) : Step D p a x b y
  | edge {a b : Finset V} {i j : V}
      (ha : a ∈ D) (hb : b ∈ D) (ia : i ∈ a) (ja : j ∈ a) (ib : i ∈ b) (jb : j ∈ b)
      (ne : i ≠ j) : Step D p a (p j-p i) b (p j-p i)

  | along {a b : Finset V} {i j : V} {x y : Vec}
      (ha : a ∈ D) (hb : b ∈ D) (ia : i ∈ a) (ja : j ∈ a) (ib : i ∈ b) (jb : j ∈ b)
      (axis : p j-p i ≠ 0) (nx : x ≠ 0) (ny : y ≠ 0)
      (parallel : det (p j-p i) x = 0 ∨ det (p j-p i) y = 0) :
      Step D p a x b y

theorem multiple {x y : Vec} (nx : x ≠ 0) (h : det x y = 0) :
    ∃ t : ℝ, y = t • x := by
  by_cases ax : x.1 = 0
  · have ay : x.2 ≠ 0 := fun k => nx (Prod.ext ax k)
    have yx : y.1 = 0 := by
      simp only [det,ax,zero_mul,zero_sub,neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left ay
    exact ⟨y.2 / x.2,Prod.ext (by simp [yx,ax]) (by simp [ay])⟩
  refine ⟨y.1 / x.1,Prod.ext (by simp [ax]) ?_⟩
  change y.2 = y.1 / x.1 * x.2
  rw [div_mul_eq_mul_div,eq_div_iff ax]
  unfold det at h
  linarith

namespace Gauge
variable (G : Gauge D p q)

def lift (a : Finset V) := (G.chart a).f
def offset (a : Finset V) := entry G.chart G.shift a

theorem neg (a : Finset V) (x : Vec) : G.lift a (-x) = -G.lift a x :=
  (G.chart a).neg x

theorem even (a : Finset V) (x : Vec) : G.offset a (-x) = G.offset a x :=
  entry_neg _ _ _ _

theorem local_step (a : Finset V) (hx : x ≠ 0) (hy : y ≠ 0) :
    count (G.lift a x) (G.lift a y) - count x y = G.offset a y - G.offset a x :=
  entry_pair _ _ _ hx hy

theorem aligned_ray {i j : V}
    (ha : a ∈ D) (hb : b ∈ D) (ia : i ∈ a) (ja : j ∈ a) (ib : i ∈ b) (jb : j ∈ b)
    (axis : p j-p i ≠ 0) (nx : x ≠ 0) (par : det (p j-p i) x = 0) :
    G.lift a x = G.lift b x ∧ G.offset a x = G.offset b x := by
  have ne : i ≠ j := fun e => axis (by rw [e,sub_self])
  have e : G.offset a (p j-p i) = G.offset b (p j-p i) := G.meet a ha b hb i ia j ja ib jb ne
  have u := G.local_step a axis nx
  have v := G.local_step b axis nx
  change (G.chart a).delta (p j-p i) x = _ at u
  change (G.chart b).delta (p j-p i) x = _ at v
  rw [Map.zero _ par] at u v
  constructor
  · obtain ⟨l,rfl⟩ := multiple axis par
    rw [lift,lift,(G.linear _).2,(G.linear _).2,G.fit a ha i ia j ja,G.fit b hb i ib j jb]
  omega

theorem step (h : Step D p a x b y) :
    count (G.lift a x) (G.lift b y) - count x y = G.offset b y - G.offset a x := by
  cases h with
  | face hx hy => exact G.local_step _ hx hy
  | @edge b i j ha hb ia ja ib jb ne =>
    have e : G.offset a (p j-p i) = G.offset b (p j-p i) := G.meet a ha b hb i ia j ja ib jb ne
    unfold lift
    rw [G.fit a ha i ia j ja,G.fit b hb i ib j jb,e,count_self,count_self,sub_self,sub_self]
  | @seam b i j x y ha hb ia ja ib jb hx hy =>
    have ne : i ≠ j := fun h => (nonzero hx).1 (by rw [h,sub_self])
    have e : G.offset a (p j-p i) = G.offset b (p j-p i) := G.meet a ha b hb i ia j ja ib jb ne
    have u := G.local_step a (nonzero hx).1 (nonzero hx).2
    have v := G.local_step b (nonzero hy).1 (nonzero hy).2
    have f : G.lift a (p j-p i) = G.lift b (p j-p i) :=
      (G.fit a ha i ia j ja).trans (G.fit b hb i ib j jb).symm
    have jx : 0 < det (G.lift a (p j-p i)) (G.lift a x) := ((G.chart a).pos _ _).mpr hx
    have jy : 0 < det (G.lift a (p j-p i)) (G.lift b y) := by
      rw [f]; exact ((G.chart b).pos _ _).mpr hy
    rw [semicircle hx hy,semicircle jx jy]
    rw [← f] at v
    omega
  | @along b i j x y ha hb ia ja ib jb axis nx ny parallel =>
    rcases parallel with k|k
    · obtain ⟨m,n⟩ := G.aligned_ray ha hb ia ja ib jb axis nx k
      rw [m,n]; exact G.local_step b nx ny
    · obtain ⟨m,n⟩ := G.aligned_ray ha hb ia ja ib jb axis ny k
      rw [← m,← n]; exact G.local_step a nx ny

theorem center {c : Finset V} {z : Vec}
    (ab : Step D p a (-x) b y) (bc : Step D p b (-y) c z)
    (ca : Step D p c (-z) a x) :
    orient (G.lift a x) (G.lift b y) (G.lift c z) = orient x y z := by
  have u := G.step ab
  have v := G.step bc
  have w := G.step ca
  rw [G.neg,G.even] at u v w
  unfold orient
  omega

theorem openStep (h : Step D p a x b y) (turn : OpenTurn x y) :
    OpenTurn (G.lift a x) (G.lift b y) := by
  cases h with
  | face =>
    obtain ⟨t,u,v⟩ := turn
    exact ⟨G.lift a t,((G.chart a).pos _ _).mpr u,((G.chart a).pos _ _).mpr v⟩
  | @edge b i j ha hb ia ja ib jb ne =>
    have f : G.lift a (p j-p i) = G.lift b (p j-p i) :=
      (G.fit a ha i ia j ja).trans (G.fit b hb i ib j jb).symm
    obtain ⟨t,u,v⟩ := turn
    rw [← f]
    exact ⟨G.lift a t,((G.chart a).pos _ _).mpr u,((G.chart a).pos _ _).mpr v⟩
  | @seam b i j x y ha hb ia ja ib jb hx hy =>
    have f : G.lift a (p j-p i) = G.lift b (p j-p i) :=
      (G.fit a ha i ia j ja).trans (G.fit b hb i ib j jb).symm
    exact ⟨G.lift a (p j-p i),((G.chart a).pos _ _).mpr hx,
      by rw [f]; exact ((G.chart b).pos _ _).mpr hy⟩
  | @along b i j x y ha hb ia ja ib jb axis nx ny parallel =>
    obtain ⟨t,u,v⟩ := turn
    rcases parallel with k|k
    · rw [(G.aligned_ray ha hb ia ja ib jb axis nx k).1]
      exact ⟨G.lift b t,((G.chart b).pos _ _).mpr u,((G.chart b).pos _ _).mpr v⟩
    · rw [← (G.aligned_ray ha hb ia ja ib jb axis ny k).1]
      exact ⟨G.lift a t,((G.chart a).pos _ _).mpr u,((G.chart a).pos _ _).mpr v⟩

end Gauge
end Wind

end
end Oct.Lattice
