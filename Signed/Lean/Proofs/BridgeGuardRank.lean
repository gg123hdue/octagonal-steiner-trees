import MotionSeed
import MotionGuard
import OctLatticeSeam
/-! Planar parabola model for a boundary cycle. No unit lengths or global embedding of the physical disk are used. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace Oct.Bridge.Rooted.Guarded
open Oct.Lattice Oct.Marked Oct.Motion
open Oct.Lattice.Wind hiding count
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {A : Motion.Mesh V} {p : V → XY}

def backwards (c : A.Cycle) : A.Cycle where
  r i := (Fintype.card V - 1) - c.r i
  bound i := by have h := c.bound i; omega
  inj := by
    intro i j eq
    change Fintype.card V - 1 - c.r i = Fintype.card V - 1 - c.r j at eq
    have l := c.bound i
    have r := c.bound j
    exact c.inj (by omega)
  nc := by
    intro i j k l a b h g u
    exact c.nc l k j i (Mesh.swap_share b) (Mesh.swap_share a)
      (by omega) (by omega) (by omega)

theorem opposite (c : A.Cycle) (i j k : V) :
    Around (backwards c |>.r i) (backwards c |>.r j) (backwards c |>.r k) ↔
      Around (c.r k) (c.r j) (c.r i) := by
  have rev (x y : V) : (backwards c).r x < (backwards c).r y ↔ c.r y < c.r x := by
    have a := c.bound x
    have b := c.bound y
    simp only [backwards]
    omega
  simp only [Around,rev]
  tauto

theorem sides (c : A.Cycle) {i j k l : V} (a : A.shares i j) (b : A.shares k l)
    (h : Around (c.r i) (c.r k) (c.r j)) (g : Around (c.r i) (c.r j) (c.r l)) : False := by
  have s := c.nc i k j l a b
  have t := c.nc k j l i b (Mesh.swap_share a)
  have u := c.nc j l i k (Mesh.swap_share a) (Mesh.swap_share b)
  have v := c.nc l i k j (Mesh.swap_share b) a
  rcases h with ⟨ik,kj⟩ | ⟨kj,ji⟩ | ⟨ji,ik⟩ <;> rcases g with ⟨ij,jl⟩ | ⟨jl,li⟩ | ⟨li,ij⟩
  · exact s ik kj jl
  · exact s ik kj jl
  · exact v li ik kj
  · exact ji.not_ge ij.le
  · exact t kj jl li
  · exact ji.not_ge ij.le
  · exact ji.not_ge ij.le
  · exact u jl li ik
  · exact ji.not_ge ij.le

theorem visible (c : A.Cycle) {b : Finset V} (hb : b ∈ A.faces) {v : V} (hv : v ∉ b) :
    ∃ i j k, b = {i,j,k} ∧ Around (c.r i) (c.r v) (c.r j) ∧ Around (c.r i) (c.r j) (c.r k) := by
  have ne (i : V) (hi : i ∈ b) : c.r i ≠ c.r v := fun e => hv ((c.inj e) ▸ hi)
  let t (i : V) := if c.r v < c.r i then c.r i else Fintype.card V + c.r i
  have inj : Function.Injective t := by
    intro i j eq
    apply c.inj
    have a := c.bound i
    have b := c.bound j
    unfold t at eq
    split_ifs at eq <;> omega
  have card := A.polygon.card _ hb
  obtain ⟨i,hi,last⟩ := b.exists_max_image t (card_pos.mp (by omega))
  obtain ⟨j,hj,first⟩ := b.exists_min_image t (card_pos.mp (by omega))
  have d : i ≠ j := by
    rintro rfl
    have sm : b ⊆ {i} := fun k hk => mem_singleton.mpr (inj (le_antisymm (last k hk) (first k hk)))
    have z := card_le_card sm
    simp [card] at z
  obtain ⟨k,S⟩ := A.complete_triangle (f:=⟨b,hb⟩) d hi hj
  have hk : k ∈ b := by change k ∈ (⟨b,hb⟩ : Face A.faces).val; rw [S.eq];simp
  have x := (first k hk).lt_of_ne (inj.ne S.jk)
  have y := (last k hk).lt_of_ne (inj.ne S.ik.symm)
  have a := ne i hi
  have z := ne j hj
  have f := c.bound i
  have g := c.bound k
  have s := c.bound j
  refine ⟨i,j,k,S.eq,?_⟩
  unfold t at x y
  unfold Around
  split_ifs at x y <;> omega

theorem no_overlap (c : A.Cycle) {a b : Finset V} (ha : a ∈ A.faces) (hb : b ∈ A.faces)
    {w z : V → ℝ} (hw : w ∈ simplex a) (hz : z ∈ simplex b)
    (eq : project c.r a w = project c.r b z) {v : V} (va : v ∈ a) (pos : 0 < w v) : v ∈ b := by
  by_contra no
  obtain ⟨i,j,k,rfl,s,t⟩ := visible c hb no
  have edge : A.shares i j := ⟨⟨_,hb⟩,by simp,by simp⟩
  have right : 0 ≤ Lattice.det (side c.r i j) (project c.r {i,j,k} z - mark (c.r i)) := by
    rw [project_det _ _ _ hz]
    refine sum_nonneg (fun l hl => mul_nonneg (hz.1 l) ?_)
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · simp [Lattice.det]
    · unfold side Lattice.det; exact le_of_eq (by ring)
    exact (ccw_of_around t).le

  rw [← eq,project_det _ _ _ hw] at right
  have neg : Lattice.det (side c.r i j) (side c.r i v) < 0 := by
    rw [det_rev]
    exact neg_neg_of_pos (ccw_of_around s)
  refine (sum_neg' (f:=fun l => w l * Lattice.det (side c.r i j) (mark (c.r l) - mark (c.r i)))
    (fun l hl => mul_nonpos_of_nonneg_of_nonpos (hw.1 l) ?_)
    ⟨v,va,mul_neg_of_pos_of_neg pos neg⟩).not_ge right
  exact le_of_not_gt (fun h =>
    sides c edge (show A.shares v l from ⟨⟨_,ha⟩,va,hl⟩) s (around_of_ccw h))

def target (c : A.Cycle) (i : V) := mark (c.r i)
def output (c : A.Cycle) (x : A.Pt) := A.coords (target c) x

theorem injective (c : A.Cycle) : Function.Injective (output c) := by
  intro x y h
  obtain ⟨a,ha,hx⟩ := x.property
  obtain ⟨b,hb,hy⟩ := y.property
  change project c.r (vertices A.faces) x.val = project c.r (vertices A.faces) y.val at h
  have eq : project c.r a x.val = project c.r b y.val := by
    rw [project_subset _ (in_vertices ha) hx,project_subset _ (in_vertices hb) hy,h]
  have zero (i : V) (hi : i ∉ b) : x.val i = 0 := by
    by_cases h : i ∈ a
    · exact le_antisymm (le_of_not_gt (fun e => hi (no_overlap c ha hb hx hy eq h e))) (hx.1 i)
    exact hx.2.1 i h
  have hxb : x.val ∈ simplex b :=
    ⟨hx.1,zero,(sum_subset (in_vertices hb) (fun i _ hi => zero i hi)).trans (simplex_point x).2.2⟩
  apply Subtype.ext
  apply injective_face (n:=c.r) (A.polygon.card _ hb) (fun _ _ _ _ e => c.inj e) hxb hy
  rw [project_subset _ (in_vertices hb) hxb,project_subset _ (in_vertices hb) hy,h]

theorem target_positive (c : A.Cycle) : Positive A.faces (Motion.Mesh.placement (target c)) :=
  fun _ _ _ _ _ _ _ h => injective c (congrArg Plane.pt h)

theorem high_at (c : A.Cycle) (i : ℕ) (x : A.Pt)
    (hn : ∀ j, c.r j = i → x ≠ A.atLabel j) : high i (output c x) := by
  have sp := simplex_point x
  have cover : ∃ j ∈ vertices A.faces, c.r j ≠ i ∧ 0 < x.val j := by
    by_contra! g
    obtain ⟨j,hj,h⟩ : ∃ j ∈ vertices A.faces, 0 < x.val j := by
      by_contra! n
      exact (sum_nonpos n).not_gt (sp.2.2.symm ▸ zero_lt_one)
    have eq : c.r j = i := by_contra (fun ne => h.not_ge (g j hj ne))
    have vanish (k : V) (m : k ∈ vertices A.faces) (e : k ≠ j) : x.val k = 0 :=
      le_antisymm (g k m (fun b => e (c.inj (b.trans eq.symm)))) (sp.1 k)
    apply hn j eq
    apply Subtype.ext
    funext k
    change x.val k = dirac j k
    by_cases e : k = j
    · subst k
      have s := sp.2.2
      rw [sum_eq_single_of_mem j hj vanish] at s
      simp [dirac,s]
    simp [dirac,e,vanish k (A.full k) e]
  obtain ⟨j,hj,ne,h⟩ := cover
  change 0 < Lattice.det (tangent i) (project c.r (vertices A.faces) x.val - mark i)
  rw [project_det _ _ _ sp]
  refine sum_pos' (fun k _ => mul_nonneg (sp.1 k) ?_) ⟨j,hj,mul_pos h (above ne.symm)⟩
  by_cases e : c.r k = i
  · simp [e,Lattice.det]
  exact (above (Ne.symm e)).le

end Oct.Bridge.Rooted.Guarded
