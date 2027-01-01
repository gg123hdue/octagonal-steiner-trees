import MotionSpokeLinear

/-! A universal finite list of supporting words for the eight-direction
norm. A word contains at most n-1 linear terms on n labels. Its length
bound uses the smooth distance to the target as a strictly decreasing
rank. The list is independent of the triangulation and of the pair. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.Smooth Filter
open scoped Topology Classical
namespace Oct.Motion.Spoke

def faceForm (i : Fin 4) : Form :=
  { toFun := E i, map_add' := E_add i, map_smul' := E_smul i }

def facets : Finset Form :=
  Finset.univ.image faceForm ∪ Finset.univ.image (fun i => - faceForm i)

theorem finite_support (u : XY) : ∃ π ∈ facets, Norming π u := by
  obtain ⟨i,eq⟩ := E_attain u
  rcases le_total 0 (E i u) with pos|neg
  · refine ⟨faceForm i,Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨i,Finset.mem_univ _,rfl⟩),?_⟩
    exact ⟨fun v => (le_abs_self _).trans (E_le i v),(abs_of_nonneg pos).symm.trans eq⟩
  · refine ⟨-faceForm i,Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i,Finset.mem_univ _,rfl⟩),?_⟩
    exact ⟨fun v => (neg_le_abs _).trans (E_le i v),(abs_of_nonpos neg).symm.trans eq⟩

variable {V : Type} [Fintype V]

def letters (V : Type) [Fintype V] : Finset (Pay V) :=
  (facets ×ˢ (Finset.univ : Finset (V × V))).image fun c => segment c.1 c.2.1 c.2.2

def words (V : Type) [Fintype V] : ℕ → Finset (Pay V)
  | 0 => {0}
  | k+1 => insert 0 ((letters V ×ˢ words V k).image fun c => c.1 + c.2)

theorem zero_word (k : ℕ) : (0 : Pay V) ∈ words V k := by
  cases k <;> simp [words]

theorem add_letter {π : Form} {k : ℕ} {W : Pay V} (hp : π ∈ facets)
    (hW : W ∈ words V k) (a z : V) : segment π a z + W ∈ words V (k+1) := by
  have token : segment π a z ∈ letters V :=
    Finset.mem_image.mpr ⟨(π,a,z),Finset.mem_product.mpr ⟨hp,Finset.mem_univ _⟩,rfl⟩
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(segment π a z,W),Finset.mem_product.mpr ⟨token,hW⟩,rfl⟩)

variable [DecidableEq V] {T : Mesh V} {p : V → XY} {a b z y : V} {σ : Form} {W : Pay V}

theorem finite_extend (hp : Positive T.faces (Mesh.placement p))
    (az : a ≠ z) (jump : T.between 0 p (T.atLabel a) (T.atLabel b) (T.atLabel z))
    (line : Direct p (T.atLabel a) (T.atLabel z))
    (tail : Certificate T p z b y σ W) (face : σ ∈ facets) :
    ∃ π ∈ facets, Certificate T p a b z π (segment π a z + W) := by
  rcases (tail.norm.le (p z - p a)).eq_or_lt with eq|lt
  · exact ⟨σ,face,prepend az jump line ⟨tail.norm.le,eq⟩ tail.value (keep hp jump tail.envelope)⟩
  obtain ⟨π,hπ,norm⟩ := finite_support (p z - p a)
  have first : 0 < (σ-π) (p a - p z) := by
    rw [← neg_sub (p z) (p a),map_neg,LinearMap.sub_apply,norm.exact]
    exact neg_pos.mpr (sub_neg.mpr lt)
  have next : 0 ≤ (σ-π) (p y - p z) := by
    rw [LinearMap.sub_apply,tail.norm.exact]
    exact sub_nonneg.mpr (norm.le _)
  obtain ⟨o,r,edge,side,hi,lo⟩ :=
    bend hp az tail.diff jump tail.first line tail.line first next
  exact ⟨π,hπ,prepend az jump line norm tail.value (splice o edge side hi lo norm tail.envelope)⟩

omit [Fintype V] in
theorem finite_direct (ne : a ≠ b) (line : Direct p (T.atLabel a) (T.atLabel b)) :
    ∃ π ∈ facets, Certificate T p a b b π (segment π a b) := by
  obtain ⟨π,hπ,norm⟩ := finite_support (p b - p a)
  refine ⟨π,hπ,ne,T.between_rev 0 p (earlier_self T p b a),
    line,norm,line.bound norm,?_⟩
  refine Eventually.of_forall fun q _ _ _ _ x _ => ?_
  have h := lower norm q x (T.atLabel b)
  rw [T.at_coords] at h
  rw [segment_apply,map_sub,map_sub]
  rw [map_sub] at h
  linarith

theorem finite_calibrate (hp : Positive T.faces (Mesh.placement p)) (ne : a ≠ b)
    (k : ℕ) (budget : (prior T p b a).card ≤ k) :
    ∃ z, ∃ π ∈ facets, ∃ W ∈ words V k, Certificate T p a b z π W := by
  induction k generalizing a with
  | zero =>
    obtain ⟨z,az,jump,_⟩ := first_leg hp ne
    have := decreases hp az jump
    omega
  | succ k ih =>
    obtain ⟨z,az,jump,line⟩ := first_leg hp ne
    by_cases zb : z = b
    · subst z
      obtain ⟨π,hπ,cert⟩ := finite_direct ne line
      exact ⟨b,π,hπ,_,by simpa only [add_zero] using add_letter hπ (zero_word k) a b,cert⟩
    have lower := decreases hp az jump
    obtain ⟨y,σ,hσ,W,hW,tail⟩ := ih zb (by omega)
    obtain ⟨π,hπ,cert⟩ := finite_extend hp az jump line tail hσ
    exact ⟨z,π,hπ,_,add_letter hπ hW a z,cert⟩

theorem finite_local (hp : Positive T.faces (Mesh.placement p)) (a b : V) :
    ∃ W ∈ words V (Fintype.card V - 1), W p = Tilt.base T p a b ∧
      ∀ᶠ q in 𝓝 p, W q ≤ Tilt.base T q a b := by
  by_cases ne : a = b
  · subst b
    have diag (q : V → XY) : Tilt.base T q a a = 0 :=
      le_antisymm (Route.nil (face:=panel T.faces) (dev:=develop T.faces (Mesh.placement q)) _).bound
        (T.polygon.joined _ _ _).nonneg
    exact ⟨0,zero_word _,(diag p).symm,Eventually.of_forall fun q => (diag q).ge⟩
  have small : (prior T p b a).card < Fintype.card V := by
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    exact ⟨Finset.subset_univ _,fun h =>
      lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ a))).2⟩
  obtain ⟨_,_,_,W,hW,cert⟩ := finite_calibrate hp ne (Fintype.card V - 1) (by omega)
  exact ⟨W,hW,cert.supports⟩

end Oct.Motion.Spoke
