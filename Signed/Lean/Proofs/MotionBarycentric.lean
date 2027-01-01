import MotionDisk
import Mathlib.Tactic.Module

/-! Exact face coordinates, valid also when the full development
has overlapping sheets. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice
namespace Oct.Motion

def area (a b c : XY) : ℝ := det (b-a) (c-a)

def beta (a b c x : XY) : ℝ := area a x c / area a b c
def gamma (a b c x : XY) : ℝ := area a b x / area a b c
def alpha (a b c x : XY) : ℝ := 1 - beta a b c x - gamma a b c x

theorem tri_identity {a b c : XY} (x : XY) (h : area a b c ≠ 0) :
    alpha a b c x • a + beta a b c x • b + gamma a b c x • c = x := by
  ext <;> simp [alpha, beta, gamma]
  all_goals
    field_simp
    simp [area, det]
    ring

theorem area_sum (a b c : XY) {u v w : ℝ} (h : u+v+w=1) :
    area a b (u • a + v • b + w • c) = w * area a b c := by
  rw [show u = 1-v-w by linarith]
  simp [area,det]
  ring

theorem along_sum (a b c : XY) (q : Axis a b) {u v w : ℝ} (h : u+v+w=1) :
    q.along (u • a + v • b + w • c) = v + w * q.along c := by
  have k := q.base
  rw [map_sub] at k
  rw [show u = 1-v-w by linarith]
  simp only [Axis.along,map_sub,map_add,map_smul,smul_eq_mul]
  linear_combination v*k

namespace Mesh
variable {V : Type} [DecidableEq V] (T : Mesh V) (p : V → XY) {i j k : V}
  {f : Face T.faces} {x y : T.Pt}

structure Triangle (f : Face T.faces) (i j k : V) : Prop where
  eq : f.val = {i,j,k}
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

theorem tri_repr (h : T.Triangle f i j k) (hx : x ∈ panel T.faces f) :
    x.val i + x.val j + x.val k = 1 ∧
    T.coords p x = x.val i • p i + x.val j • p j + x.val k • p k := by
  have sum := hx.2.2
  rw [h.eq] at sum
  refine ⟨by simpa [h.ij,h.ik,h.jk,add_assoc] using sum,?_⟩
  have sub : f.val ⊆ vertices T.faces := fun l _ => T.full l
  change ∑ l ∈ vertices T.faces, x.val l • p l = _
  rw [← Finset.sum_subset sub (f := fun l => x.val l • p l)
    (fun l _ hl => by rw [hx.2.1 _ hl,zero_smul]), h.eq]
  simp [h.ij,h.ik,h.jk,add_assoc]

theorem tri_area (h : T.Triangle f i j k) (hx : x ∈ panel T.faces f) :
    area (p i) (p j) (T.coords p x) = x.val k * area (p i) (p j) (p k) := by
  obtain ⟨s,r⟩ := T.tri_repr p h hx
  rw [r,area_sum _ _ _ s]

theorem tri_along (h : T.Triangle f i j k) (hx : x ∈ panel T.faces f)
    (q : Axis (p i) (p j)) :
    q.along (T.coords p x) = x.val j + x.val k * q.along (p k) := by
  obtain ⟨s,r⟩ := T.tri_repr p h hx
  rw [r,along_sum _ _ _ q s]

theorem tri_injective (h : T.Triangle f i j k) (nz : area (p i) (p j) (p k) ≠ 0)
    (hx : x ∈ panel T.faces f) (hy : y ∈ panel T.faces f)
    (eq : T.coords p x = T.coords p y) : x = y := by
  have ne : p i ≠ p j := by
    intro he
    apply nz
    simp [area,det,he]
  let q := Axis.construct ne
  have keq : x.val k = y.val k := by
    apply mul_right_cancel₀ nz
    rw [← T.tri_area p h hx, ← T.tri_area p h hy, eq]
  have jeq : x.val j = y.val j := by
    have ht := T.tri_along p h hx q
    rw [eq, T.tri_along p h hy q, keq] at ht
    exact (add_right_cancel ht).symm
  have ieq : x.val i = y.val i := by
    linarith [(T.tri_repr p h hx).1, (T.tri_repr p h hy).1]
  apply Subtype.ext
  funext l
  by_cases hl : l ∈ f.val
  · simp only [h.eq, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl|rfl|rfl <;> assumption
  · exact (hx.2.1 _ hl).trans (hy.2.1 _ hl).symm


theorem tri_solve (h : T.Triangle f i j k) {u v w : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1) :
    ∃ x ∈ panel T.faces f, T.coords p x = u • p i + v • p j + w • p k := by
  let r : V → ℝ := fun l => (if l = i then u else 0) +
    (if l = j then v else 0) + (if l = k then w else 0)
  have ri : r i = u := by simp [r,h.ij,h.ik]
  have rj : r j = v := by simp [r,h.ij.symm,h.jk]
  have rk : r k = w := by simp [r,h.ik.symm,h.jk.symm]
  have hr : r ∈ simplex f.val := by
    refine ⟨?_,?_,?_⟩
    · intro l
      unfold r
      split_ifs <;> linarith
    · intro l hl
      simp only [h.eq, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [r,hl.1,hl.2.1,hl.2.2]
    · rw [h.eq]
      simpa [h.ij,h.ik,h.jk,ri,rj,rk,add_assoc] using hs
  let x : T.Pt := ⟨r,f.val,f.property,hr⟩
  refine ⟨x,hr,?_⟩
  simpa only [x,ri,rj,rk] using (T.tri_repr p h (x:=x) hr).2

theorem tri_inverse (h : T.Triangle f i j k) (nz : area (p i) (p j) (p k) ≠ 0) {a : XY}
    (ha : 0 ≤ alpha (p i) (p j) (p k) a) (hb : 0 ≤ beta (p i) (p j) (p k) a)
    (hc : 0 ≤ gamma (p i) (p j) (p k) a) :
    ∃ x ∈ panel T.faces f, T.coords p x = a := by
  obtain ⟨x,hx,e⟩ := T.tri_solve p h ha hb hc (by unfold alpha; ring)
  exact ⟨x,hx,e.trans (tri_identity a nz)⟩

end Mesh
end Oct.Motion
