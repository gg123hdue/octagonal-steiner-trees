import MotionOpen
import MotionEar

/-! The star of a point is specified by its positive coordinates.
A small displacement of a developed interior point has a lift in
that star, even when the entire disk overlaps itself. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Filter
open scoped Topology
namespace Oct.Motion

theorem area_reverse (a b c : XY) : area a b c = -area a c b := by
  simp [area, det]
  ring

theorem gamma_or (a b c d x : XY) (s : area a b c * area a b d < 0) :
    0 ≤ gamma a b c x ∨ 0 ≤ gamma a b d x := by
  unfold gamma
  rcases mul_neg_iff.mp s with ⟨i,j⟩|⟨i,j⟩ <;> rcases le_total 0 (area a b x) with h|h
  · exact Or.inl (div_nonneg h i.le)
  · exact Or.inr (div_nonneg_of_nonpos h j.le)
  · exact Or.inr (div_nonneg h j.le)
  · exact Or.inl (div_nonneg_of_nonpos h i.le)

namespace Mesh
variable {V : Type} [DecidableEq V] (T : Mesh V) (p : V → XY)
  {x y z : T.Pt} {i j k : V} {f : Face T.faces}

/-- Interior of the abstract disk. All labels lie on its boundary,
as do the edges that belong to a single face. -/
def Interior (x : T.Pt) : Prop :=
  (∀ i, x ≠ T.atLabel i) ∧
  ∀ i j, i ≠ j → Number.Side T.faces i j → x.val ∉ simplex {i,j}

def Star (x y : T.Pt) : Prop := ∀ i, 0 < x.val i → 0 < y.val i

theorem star_trans (h : T.Star x y) (g : T.Star y z) : T.Star x z :=
  fun i hi => g i (h i hi)

theorem face_values (a : T.Triangle f i j k) (hx : x ∈ panel T.faces f)
    (nz : area (p i) (p j) (p k) ≠ 0) :
    alpha (p i) (p j) (p k) (T.coords p x) = x.val i ∧
    beta (p i) (p j) (p k) (T.coords p x) = x.val j ∧
    gamma (p i) (p j) (p k) (T.coords p x) = x.val k := by
  have g : gamma (p i) (p j) (p k) (T.coords p x) = x.val k := by
    rw [gamma,T.tri_area p a hx,mul_div_cancel_right₀ _ nz]
  have b : beta (p i) (p j) (p k) (T.coords p x) = x.val j := by
    have alt : T.Triangle f i k j :=
      ⟨by rw [a.eq]; ext u; simp [or_comm],a.ik,a.ij,a.jk.symm⟩
    rw [beta,area_reverse (p i) (T.coords p x),T.tri_area p alt hx,
      area_reverse (p i) (p k),mul_neg,neg_neg,mul_div_cancel_right₀ _ nz]
  refine ⟨?_,b,g⟩
  rw [alpha,b,g]
  linarith [(T.tri_repr p a hx).1]

theorem lift_face (a : T.Triangle f i j k) (hx : x ∈ panel T.faces f)
    (nz : area (p i) (p j) (p k) ≠ 0) (hi : 0 < x.val i) (hj : 0 < x.val j) :
    ∀ᶠ w : (V → XY) × XY in 𝓝 (p,T.coords p x),
      (0 < x.val k ∨ 0 ≤ gamma (w.1 i) (w.1 j) (w.1 k) w.2) →
      ∃ y, T.Star x y ∧ T.coords w.1 y = w.2 := by
  let W := (V → XY) × XY
  let α := fun w : W => alpha (w.1 i) (w.1 j) (w.1 k) w.2
  let β := fun w : W => beta (w.1 i) (w.1 j) (w.1 k) w.2
  let γ := fun w : W => gamma (w.1 i) (w.1 j) (w.1 k) w.2
  let o : W := (p,T.coords p x)
  have vc (i : V) : Continuous (fun w : W => w.1 i) := (continuous_apply i).comp continuous_fst
  have hc := area_cont (vc i) (vc j) (vc k)
  have cb : ContinuousAt β o :=
    (area_cont (vc i) continuous_snd (vc k)).continuousAt.div hc.continuousAt nz
  have cg : ContinuousAt γ o :=
    (area_cont (vc i) (vc j) continuous_snd).continuousAt.div hc.continuousAt nz
  have ca : ContinuousAt α o := (continuousAt_const.sub cb).sub cg
  obtain ⟨ea,eb,eg⟩ := T.face_values p a hx nz
  have pos : ∀ᶠ w in 𝓝 o, 0 < x.val k → 0 < γ w := by
    by_cases hk : 0 < x.val k
    · filter_upwards [continuousAt_const.eventually_lt cg (hk.trans_eq eg.symm)]
        with w hw _
      exact hw
    · exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [continuousAt_const.eventually_lt ca (hi.trans_eq ea.symm),
    continuousAt_const.eventually_lt cb (hj.trans_eq eb.symm),pos,
    hc.continuousAt.eventually_ne nz] with w u v r d valid
  obtain ⟨y,hy,e⟩ := T.tri_inverse w.1 a d u.le v.le (valid.elim (fun h => (r h).le) id)
  obtain ⟨a',b',c'⟩ := T.face_values w.1 a hy d
  rw [e] at a' b' c'
  refine ⟨y,?_,e⟩
  intro l hl
  have mem := T.pos_mem hx hl
  simp only [a.eq,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact u.trans_eq a'
  · exact v.trans_eq b'
  · exact (r hl).trans_eq c'

end Mesh
end Oct.Motion
