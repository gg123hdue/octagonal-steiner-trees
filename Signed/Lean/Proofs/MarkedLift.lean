import MarkedFrame
import MarkedStellar
import MarkedPositive

/-!
The lifting theorem for the marked-disk inequality. Its hypotheses are on
the straight drawing alone. In particular, there is no input triangulation,
path decomposition, generic-position assumption or auxiliary lift map.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked

variable {I : Type*} [DecidableEq I] {f : I → Plane} {R : ℝ}
  {P : List Plane} {K : List (Plane × Plane)}

namespace Outer

theorem triangulate (hr : 0 < R) (hf : ∀ i, dist (f i) origin ≤ R)
    (inj : Function.Injective f) (s : Finset I) :
    ∃ T : Complex (Nodes I), TriMesh T ∧ Embedded T (places R f) ∧
      vertices T = tri I ∪ s.image Sum.inr ∧
      region T (places R f) = region {tri I} (places R f) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_,mesh I,embedding f hr,by simp [vertices_tri],rfl⟩
  | @insert i s hi ih =>
    obtain ⟨T,g,em,hv,hc⟩ := ih
    have hz : places R f (.inr i) ∈ region T (places R f) := by
      rw [hc]
      exact covers f hr (f i) (by linarith [hf i])
    have apart : ∀ v ∈ vertices T, places R f (.inr i) ≠ places R f v := by
      rintro (k|j) hj eq
      · change f i = corners R k at eq
        have bound := hf i
        rw [eq] at bound
        linarith [distant hr k]
      · have e : i=j := inj eq
        subst j
        simp [hv,tri,hi] at hj
    obtain ⟨B,b,e,u,v⟩ := em.insert_point g hz apart
    refine ⟨B,b,e,?_,v.trans hc⟩
    rw [u,hv,Finset.image_insert]
    ext k
    simp

theorem radius (P : List Plane) : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ P, dist x origin ≤ R := by
  induction P with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons x P ih =>
    obtain ⟨R,hr,h⟩ := ih
    refine ⟨max R (dist x origin),hr.trans_le (le_max_left _ _),?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with e|e
    · rw [e]; exact le_max_right _ _
    · exact (h z e).trans (le_max_left _ _)

theorem line_radius {x y : Plane} (hx : dist x origin ≤ R) (hy : dist y origin ≤ R)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (line x y t) origin ≤ 3*R := by
  have first := line_dist x y t 0
  rw [line_zero,sub_zero,abs_of_nonneg ht.1] at first
  have le : t * dist x y ≤ dist x y := mul_le_of_le_one_left dist_nonneg ht.2
  linarith [dist_triangle (line x y t) x origin,dist_triangle x origin y,dist_comm origin y]

theorem away (hr : 0 < R) {x : Plane} (hx : dist x origin ≤ 3*R)
    (k : Corner) : x ≠ corners R k := by
  intro he
  rw [he] at hx
  linarith [distant hr k]

end Outer

theorem PlaneTree.endpoints (h : PlaneTree P K) (e : Plane × Plane) (he : e ∈ K) :
    e.1 ∈ P ∧ e.2 ∈ P := by
  induction h with
  | root => simp at he
  | grow prev hx y ih =>
    rcases List.mem_cons.mp he with rfl|h
    · exact ⟨List.mem_cons_of_mem _ hx,List.mem_cons_self⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

/-- A straight tree rooted away from the marked terminal leaves. A nonterminal
crossing, coincidence, overlap or tangency needs no special exclusion. -/
structure Straight (f : I → Plane) (P : List Plane) (K : List (Plane × Plane)) : Prop where
  tree : PlaneTree P K
  distinct : Function.Injective f
  sites : ∀ i, f i ∈ P
  clear : ∀ e ∈ K, ∀ t ∈ Set.Ico (0:ℝ) 1, ∀ i, line e.1 e.2 t ≠ f i

open Outer

theorem Straight.prepare [Finite I] (h : Straight f P K) (root : I) :
    ∃ R T, TriMesh T ∧ Embedded T (places R f) ∧ Located T (places R f) P K ∧
      Frame (places R f) Sum.inr (send root) root ∧
      ∀ i : I, Sum.inr i ∈ vertices T := by
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨R,hr,rad⟩ := radius P
  have hf : ∀ i, dist (f i) origin ≤ R := fun i => rad _ (h.sites i)
  obtain ⟨T,g,em,hv,hc⟩ := triangulate hr hf h.distinct Finset.univ
  have edge (e : Plane × Plane) (he : e ∈ K) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      dist (line e.1 e.2 t) origin ≤ 3*R :=
    line_radius (rad _ (h.tree.endpoints e he).1) (rad _ (h.tree.endpoints e he).2) ht
  refine ⟨R,T,g,em,⟨?_,?_,?_⟩,frame hr hf root,?_⟩
  · intro x hx
    rw [hc]
    exact covers f hr x (by linarith [rad x hx])
  · intro e he t ht
    rw [hc]
    exact covers f hr _ (edge _ he _ ht)
  · rintro e he t ht (k|i) _
    · exact away hr (edge _ he _ ⟨ht.1,ht.2.le⟩) k
    · exact h.clear _ he _ ht _
  · intro i
    rw [hv]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

def planeDist (f : I → Plane) (i j : I) : ℝ := dist (f i) (f j)

/-- Conclusions on the resulting polygon, independent of the source mesh. -/
structure Comparison (f : I → Plane) (c : ℝ) {V : Type*} [DecidableEq V]
    (D : Complex V) (p : V → Plane) (m : I → Label D) (L : List (Point D × Point D)) : Prop where
  polygon : Polygon D
  positive : Positive D p
  marks : Function.Injective m
  places : ∀ i, p (m i).val = f i
  connected : ∀ i j, Linked L (asPoint D (m i)) (asPoint D (m j))
  cost : weight (pathDist D p) L = c
  bottle : ∀ i j, MST.bottle (planeDist f) i j ≤ MST.bottle (labelDist D p) (m i) (m j)
  price : ∀ s : Finset I, MST.price (planeDist f) s ≤ MST.price (labelDist D p) (s.image m)

/-- Straight drawing to actual marked disk, with the source triangulation
constructed internally. -/
theorem Straight.lift [Finite I] (h : Straight f P K) (root : I) :
    ∃ (D : Complex (Copy (Nodes I))), ∃ p m L, Comparison f (weight dist K) D p m L := by
  obtain ⟨R,T,g,em,geo,frame,vertices⟩ := h.prepare root
  obtain ⟨D,m,L,l⟩ := plane_lift (τ := Sum.inr) g em h.tree geo
    (fun i => ⟨vertices i,h.sites i⟩)
  refine ⟨D,pull (places R f),m,L,l.sheet.polygon,l.sheet.positive g em,l.injective frame,
    ?_,l.connect,l.cost,l.bottle frame,l.price frame⟩
  intro i
  rw [pull,l.names]
  rfl

end Oct.Marked
