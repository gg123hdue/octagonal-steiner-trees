import MotionSpokeAlgebra
import MotionSpokeOrder

/-! Chords between sufficiently close points on two rays in the
abstract link of a boundary label. The two parameters can be chosen
independently, so visibility can be glued through an interior ray. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.Smooth
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] {T : Mesh V} {z : V}
    {p : V → XY} {X Y R : T.Pt}

def vec (p : V → XY) (z : V) (X : T.Pt) := T.coords p X - p z

@[simp] theorem vec_label (p : V → XY) (z i : V) :
    vec p z (T.atLabel i) = p i - p z := by simp [vec]

def Radial (p : V → XY) (z : V) (X : T.Pt) (s : ℝ) (x : T.Pt) :=
  (∀ f : Face T.faces, z ∈ f.val → X ∈ panel T.faces f → x ∈ panel T.faces f) ∧
  vec p z x = s • vec p z X

theorem radial (p : V → XY) {f : Face T.faces} (h : z ∈ f.val)
    (hx : X ∈ panel T.faces f) {s : ℝ} (lo : 0 < s) (hi : s ≤ 1) :
    ∃ x, Radial p z X s x := by
  obtain ⟨x,_,v,e⟩ := T.blend p lo.le hi (show T.atLabel z ∈ panel T.faces f from
    dirac_mem h) hx
  refine ⟨x,?_,?_⟩
  · intro g h' hX
    obtain ⟨y,hy,w,_⟩ := T.blend p lo.le hi
      (show T.atLabel z ∈ panel T.faces g from dirac_mem h') hX
    rwa [show x = y from Subtype.ext (v.trans w.symm)]
  · unfold vec
    rw [e,T.at_coords]
    unfold mix
    module

def Visible (p : V → XY) (z : V) (X Y : T.Pt) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ s t, 0 < s → 0 < t → s ≤ d → t ≤ d →
    ∀ x y, Radial p z X s x → Radial p z Y t y →
      T.rho 0 p x y ≤ G 0 (s • vec p z X - t • vec p z Y)

theorem immediate (p : V → XY) {f : Face T.faces} (h : z ∈ f.val)
    (hx : X ∈ panel T.faces f) (hy : Y ∈ panel T.faces f) : Visible p z X Y := by
  refine ⟨1,zero_lt_one,?_⟩
  intro s t _ _ _ _ x y a b
  rw [T.on_panel 0 p (a.1 f h hx) (b.1 f h hy),← a.2,← b.2]
  simp only [vec,sub_sub_sub_cancel_right,le_refl]

theorem Visible.join (first : Visible p z X R) (last : Visible p z R Y)
    {f : Face T.faces} (h : z ∈ f.val) (hr : R ∈ panel T.faces f)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hray : vec p z R = a • vec p z X + b • vec p z Y) :
    Visible p z X Y := by
  obtain ⟨d,hd,v⟩ := first
  obtain ⟨e,he,w⟩ := last
  let m := min 1 (min d e)
  have hm : 0 < m := by unfold m; positivity
  refine ⟨min (a*m) m,lt_min (mul_pos ha hm) hm,?_⟩
  intro s t hs ht ls lt x y hx hy
  obtain ⟨r,k,pr,lr,lk,uk,eq⟩ := middle ha hb hs ht hray
  have bound : r ≤ m := lr.trans ((div_le_iff₀ ha).mpr
    ((le_min_iff.mp ls).1.trans_eq (mul_comm _ _)))
  have small : m ≤ d ∧ m ≤ e := le_min_iff.mp (min_le_right _ _)
  obtain ⟨u,hu⟩ := radial p h hr pr (bound.trans (min_le_left _ _))
  refine (T.triangle 0 p x u y).trans ?_
  refine (add_le_add
    (v s r hs pr ((le_min_iff.mp ls).2.trans small.1) (bound.trans small.1) x u hx hu)
    (w r t pr ht (bound.trans small.2) ((le_min_iff.mp lt).2.trans small.2) u y hu hy)).trans ?_
  exact (split_cost 0 lk uk eq).le

end Oct.Motion.Spoke
