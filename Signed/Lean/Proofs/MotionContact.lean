import MotionStraight

/-! Disjointness of active geodesics with four distinct endpoints.
This argument treats proper intersections and collinear overlaps together.
No transversality assumption and no global injectivity of development. -/

set_option autoImplicit false
noncomputable section
open Oct.Smooth Oct.MST
namespace Oct.Motion.Surface

variable {X V : Type} [TopologicalSpace X] {n : ℕ} (s : Surface X V n)

def Arm (m x : X) : Prop :=
  s.Straight m x ∧ ∀ z, s.On m x z → z ≠ x → s.Interior z

def cost (x y : V) : ℝ := s.d (s.label x) (s.label y)

def Active (x y : V) : Prop := bottle s.cost x y = s.cost x y

theorem symmetric_active {x y : V} (h : s.Active x y) : s.Active y x := by
  have sym : ∀ i j, s.cost i j = s.cost j i := fun i j => s.sym _ _
  exact (bottle_symm sym _ _).trans (h.trans (sym _ _))

theorem alignment {m x y : X} (hm : s.Interior m)
    (hx : 0 < s.d m x) (hy : 0 < s.d m y)
    (a : s.Straight m x) (b : s.Straight m y) (k : s.On x y m) :
    (s.d m x)⁻¹ • (s.p x - s.p m) = (s.d m y)⁻¹ • (s.p m - s.p y) := by
  have h := s.join hm hx hy a b k
  apply strict_equality n hx hy _ b
  · rw [sub_add_sub_cancel, h]
    unfold On at k
    rwa [s.sym m x, eq_comm]
  · rw [Oct.Rounded.G_sub_comm]
    exact a

variable [CompactSpace X]

theorem arm_of_active {x y : V} {m : X} (hm : s.Interior m)
    (hxy : x ≠ y) (act : s.Active x y) (h : s.On (s.label x) (s.label y) m) :
    s.Arm m (s.label y) := by
  have hc := s.clear_if_active act
  have hs := s.straight_of_clear (s.inj.ne hxy) hc
  refine ⟨(s.substraight hs h).2, ?_⟩
  intro z hz hzy i e
  obtain ⟨a,b⟩ := s.on_extend h hz
  rcases hc i (e ▸ b) with k | k
  · have he := e.trans k
    rw [he] at a
    unfold On at a
    rw [s.diag] at a
    linarith [s.pos (hm x), s.nonneg (s.label x) m]
  · exact hzy (e.trans k)

/-- At a contact, an endpoint no farther than either end of an active
arc must equal one of its endpoints. Otherwise the ultrametric forces
a second minimizing continuation, which cannot branch. -/
theorem short_contact {m : X} {i j k : V} (hm : s.Interior m)
    (a : s.Arm m (s.label i)) (b : s.Arm m (s.label j)) (c : s.Arm m (s.label k))
    (p : s.On (s.label j) (s.label k) m) (e : s.Active j k)
    (hj : s.d m (s.label i) ≤ s.d m (s.label j))
    (hk : s.d m (s.label i) ≤ s.d m (s.label k)) : i = j ∨ i = k := by
  have via : s.cost j k ≤ max (s.d (s.label j) (s.label i)) (s.d (s.label i) (s.label k)) :=
    e.ge.trans ((bottle_tri s.cost j i k).trans (max_le_max
      (bottle_edge (s.nonneg _ _)) (bottle_edge (s.nonneg _ _))))
  have cross := s.alignment hm (s.pos (hm j)) (s.pos (hm k)) b.1 c.1 p
  have other := s.alignment hm (s.pos (hm k)) (s.pos (hm j)) c.1 b.1 (s.reverse_on p)
  unfold On at p
  unfold cost at via
  rcases le_max_iff.mp via with v | v
  · have h := s.tri (s.label j) m (s.label i)
    have new : s.On (s.label j) (s.label i) m := by unfold On; linarith
    have di : s.d m (s.label i) = s.d m (s.label k) := by linarith
    have u := s.alignment hm (s.pos (hm j)) (s.pos (hm i)) b.1 a.1 new
    rw [di] at u
    have he := smul_right_injective _ (inv_ne_zero (s.pos (hm k)).ne') (u.symm.trans cross)
    exact Or.inr (s.inj (s.coalesce a.1 c.1 (sub_right_inj.mp he) a.2))
  · have h := s.tri (s.label i) m (s.label k)
    rw [s.sym (s.label i) m] at h
    rw [s.sym (s.label j) m] at p
    have new : s.On (s.label i) (s.label k) m := by
      unfold On; rw [s.sym (s.label i) m]; linarith
    have di : s.d m (s.label i) = s.d m (s.label j) := by linarith
    have u := s.alignment hm (s.pos (hm k)) (s.pos (hm i)) c.1 a.1 (s.reverse_on new)
    rw [di] at u
    have he := smul_right_injective _ (inv_ne_zero (s.pos (hm j)).ne') (u.symm.trans other)
    exact Or.inl (s.inj (s.coalesce a.1 b.1 (sub_right_inj.mp he) a.2))

theorem disjoint {m : X} {x y z w : V}
    (xz : x ≠ z) (yw : y ≠ w) (xy : x ≠ y) (xw : x ≠ w) (zy : z ≠ y) (zw : z ≠ w)
    (a : s.Active x z) (b : s.Active y w)
    (p : s.On (s.label x) (s.label z) m) (q : s.On (s.label y) (s.label w) m) :
    False := by
  have hm : s.Interior m := by
    intro i h
    have k := (s.clear_if_active a) i (h ▸ p)
    have l := (s.clear_if_active b) i (h ▸ q)
    rcases k with k|k <;> rcases l with l|l
    · exact xy (s.inj (k.symm.trans l))
    · exact xw (s.inj (k.symm.trans l))
    · exact zy (s.inj (k.symm.trans l))
    · exact zw (s.inj (k.symm.trans l))
  have az := s.arm_of_active hm xz a p
  have ax := s.arm_of_active hm xz.symm (s.symmetric_active a) (s.reverse_on p)
  have aw := s.arm_of_active hm yw b q
  have ay := s.arm_of_active hm yw.symm (s.symmetric_active b) (s.reverse_on q)
  let d (i : V) := s.d m (s.label i)
  rcases le_total (min (d x) (d z)) (min (d y) (d w)) with h|h
  · rcases le_total (d x) (d z) with h'|h'
    · rw [min_eq_left h', le_min_iff] at h
      exact (s.short_contact hm ax ay aw q b h.1 h.2).elim xy xw
    · rw [min_eq_right h', le_min_iff] at h
      exact (s.short_contact hm az ay aw q b h.1 h.2).elim zy zw
  · rcases le_total (d y) (d w) with h'|h'
    · rw [min_eq_left h', le_min_iff] at h
      exact (s.short_contact hm ay ax az p a h.1 h.2).elim xy.symm zy.symm
    · rw [min_eq_right h', le_min_iff] at h
      exact (s.short_contact hm aw ax az p a h.1 h.2).elim xw.symm zw.symm

end Oct.Motion.Surface
