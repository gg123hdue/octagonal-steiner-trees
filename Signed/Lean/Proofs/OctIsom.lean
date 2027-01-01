import OctRename

/-! A bijection of actual vertices respecting faces and developed
coordinates preserves all intrinsic metrics and all marked costs. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
    {D : Complex V} {B : Complex W} {p : V → Plane} {p' : W → Plane}
    {f : V → W} {g : W → V}

structure IsoDisk (D : Complex V) (B : Complex W) (p : V → Plane) (p' : W → Plane) where
  toW : V → W
  toV : W → V
  left : ∀ i ∈ vertices D, toV (toW i)=i
  right : ∀ j ∈ vertices B, toW (toV j)=j
  faces : ∀ a ∈ D, a.image toW ∈ B
  back : ∀ a ∈ B, a.image toV ∈ D
  place : ∀ i ∈ vertices D, p' (toW i) = p i

namespace IsoDisk
variable (e : IsoDisk D B p p')

theorem inside (i : V) (hi : i ∈ vertices D) : e.toW i ∈ vertices B := by
  obtain ⟨a,ha,hm⟩ := mem_vertices.mp hi
  exact in_vertices (e.faces _ ha) (mem_image_of_mem _ hm)

theorem outside (j : W) (hj : j ∈ vertices B) : e.toV j ∈ vertices D := by
  obtain ⟨a,ha,hm⟩ := mem_vertices.mp hj
  exact in_vertices (e.back _ ha) (mem_image_of_mem _ hm)

def rev : IsoDisk B D p' p :=
  ⟨e.toV,e.toW,e.right,e.left,e.back,e.faces,
    fun j hj => by rw [← e.place _ (e.outside _ hj), e.right j hj]⟩

theorem single : Set.InjOn e.toW (↑(vertices D)) := by
  intro i hi j hj eq
  exact (e.left i hi).symm.trans ((congrArg e.toV eq).trans (e.left j hj))

theorem all : (vertices D).image e.toW = vertices B := by
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact e.inside _ hi
  · intro h
    exact mem_image.mpr ⟨_,e.outside _ h,e.right _ h⟩

theorem pushface {a : Finset V} (h : a ⊆ vertices D) :
    (a.image e.toW).image e.toV = a := by
  rw [image_image,image_congr (show Set.EqOn (e.toV ∘ e.toW) id (↑a)
    from fun i hi => e.left _ (h hi)),image_id]

theorem maps : relabel D e.toW = B := by
  ext b
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact e.faces _ ha
  · intro h
    exact mem_image.mpr ⟨_,e.back _ h,e.rev.pushface (in_vertices h)⟩

include e in
theorem valid (h : Valid D p) : Valid B p' := by
  have y := h.relabel e.toW e.single e.place
  rwa [e.maps] at y

include e in
theorem polygon : Polygon D → Polygon B := by
  intro g
  have y := g.relabel e.toW e.single
  rwa [e.maps] at y

def label (i : Label D) : Label B := ⟨e.toW i.val,e.inside _ i.property⟩
theorem lab_inv (i : Label D) : e.rev.label (e.label i) = i := Subtype.ext (e.left _ i.property)
theorem lab_inj : Function.Injective e.label :=
  Function.LeftInverse.injective (g:=e.rev.label) e.lab_inv

def liftCoord (x : V → ℝ) (j : W) := if j ∈ vertices B then x (e.toV j) else 0

theorem read (x : V → ℝ) (i : V) (hi : i ∈ vertices D) :
    e.liftCoord x (e.toW i) = x i := by simp [liftCoord,e.inside _ hi,e.left _ hi]

theorem lifts {a : Finset V} {x : V → ℝ} (ha : a ∈ D) (hx : x ∈ simplex a) :
    e.liftCoord x ∈ simplex (a.image e.toW) := by
  refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
  · unfold liftCoord
    split
    · exact hx.1 _
    · exact le_rfl
  · by_cases h : j ∈ vertices B
    · have ne : e.toV j ∉ a := fun h' => hj (mem_image.mpr ⟨_,h',e.right j h⟩)
      simp [liftCoord,h,hx.2.1 _ ne]
    · simp [liftCoord,h]
  · have sub := in_vertices ha
    rw [sum_image (e.single.mono sub)]
    exact (sum_congr rfl fun i hi => e.read _ i (sub hi)).trans hx.2.2

def point (x : Point D) : Point B :=
  ⟨e.liftCoord x.val, by
    obtain ⟨a,ha,hx⟩ := x.property
    exact ⟨_,e.faces a ha,e.lifts ha hx⟩⟩


theorem face (a : Face D) {x : Point D} (h : x ∈ panel D a) :
    e.point x ∈ panel B ⟨a.val.image e.toW,e.faces _ a.property⟩ :=
  e.lifts a.property h

theorem point_eval (x : Point D) {i : V} (hi : i ∈ vertices D) :
    (e.point x).val (e.toW i) = x.val i := e.read x.val i hi

theorem point_lab (i : Label D) :
    e.point (asPoint D i) = asPoint B (e.label i) := by
  apply Subtype.ext
  funext j
  by_cases hj : j ∈ vertices B
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp (e.all.symm ▸ hj : j ∈ (vertices D).image e.toW)
    rw [e.point_eval _ hk]
    have he : e.toW k = e.toW i.val ↔ k=i.val :=
      ⟨fun h => e.single hk i.property h, congrArg _⟩
    simp [asPoint,dirac,label,he]
  · exact ((simplex_point _).2.1 _ hj).trans ((simplex_point _).2.1 _ hj).symm

theorem point_inv (x : Point D) : e.rev.point (e.point x) = x := by
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ vertices D
  · change (if i ∈ vertices D then (e.point x).val (e.toW i) else 0) = _
    rw [ite_eq_left hi,e.point_eval _ hi]
  · exact ((simplex_point _).2.1 _ hi).trans ((simplex_point _).2.1 _ hi).symm

theorem develop_point (x : Point D) :
    develop B p' (e.point x) = develop D p x := by
  apply Plane.ext
  change (∑ i ∈ vertices B, (e.point x).val i • (p' i).pt) =
    ∑ i ∈ vertices D, x.val i • (p i).pt
  rw [show (∑ i ∈ vertices B, (e.point x).val i • (p' i).pt) =
    (∑ i ∈ (vertices D).image e.toW, (e.point x).val i • (p' i).pt) by rw [e.all],
    sum_image e.single]
  exact sum_congr rfl fun i hi => by rw [e.point_eval _ hi,e.place _ hi]

variable {E : Type*} [PseudoMetricSpace E]

theorem metric_le (r : Polygon D) (u : Plane → E) (x y : Point D) :
    intrinsic (panel B) (u ∘ develop B p') (e.point x) (e.point y) ≤
    intrinsic (panel D) (u ∘ develop D p) x y := by
  refine (((r.joined p x y).changeDev (u ∘ develop D p)).short_map e.point
    (f:=panel B) (g:=u ∘ develop B p') ?_).2
  intro a b c hb hc
  have h := Route.one (face:=panel B) (dev:=u ∘ develop B p') _ (e.face a hb) (e.face a hc)
  exact ⟨h.joined, by simpa only [Function.comp_apply,e.develop_point] using h.bound⟩

theorem metric (r : Polygon D) (u : Plane → E) (x y : Point D) :
    intrinsic (panel B) (u ∘ develop B p') (e.point x) (e.point y) =
    intrinsic (panel D) (u ∘ develop D p) x y := by
  refine le_antisymm (e.metric_le r u x y) ?_
  have h := e.rev.metric_le (e.polygon r) u (e.point x) (e.point y)
  rwa [e.point_inv,e.point_inv] at h


theorem wire_eq (r : Polygon D) (u : Plane → E) (i j : Label D) :
    wire B p' u (e.label i) (e.label j) = wire D p u i j := by
  have he := e.metric r u (asPoint _ i) (asPoint _ j)
  rw [e.point_lab,e.point_lab] at he
  exact he

theorem price_eq (r : Polygon D) (u : Plane → E) (s : Finset (Label D)) :
    MST.price (wire B p' u) (s.image e.label) = MST.price (wire D p u) s :=
  MST.price_retract (r.wire_sym p u) ((e.polygon r).wire_sym p' u) e.label e.rev.label
    (fun i j => (e.wire_eq r u i j).le)
    (fun i j => (e.rev.wire_eq (e.polygon r) u i j).le) (fun i _ => e.lab_inv i)

theorem steiner_le (r : Polygon D) (s : Finset (Label D)) :
    markedS B p' (s.image e.label) ≤ markedS D p s := by
  obtain ⟨K,g,w,_⟩ := r.steiner_min p (s.image (asPoint D))
  have h := g.image e.point
  rw [image_image] at h
  have hi : e.point ∘ asPoint D = asPoint B ∘ e.label := funext e.point_lab
  rw [hi,←image_image] at h
  unfold markedS
  rw [←w]
  exact (Marked.steiner_le ((e.polygon r).travel p') h).trans
    (weight_mono e.point K fun j _ => e.metric_le r id j.1 j.2)

theorem steiner_eq (r : Polygon D) (s : Finset (Label D)) :
    markedS B p' (s.image e.label) = markedS D p s := by
  refine le_antisymm (e.steiner_le r s) ?_
  have h := e.rev.steiner_le (e.polygon r) (s.image e.label)
  have hi : e.rev.label ∘ e.label = id := funext e.lab_inv
  rwa [image_image,hi,image_id] at h

def of_left (f : V → W) (g : W → V) (left : ∀ i ∈ vertices D, g (f i)=i)
    (hp : ∀ i ∈ vertices D, p' (f i)=p i) : IsoDisk D (relabel D f) p p' where
  toW := f
  toV := g
  left := left
  right := by
    rw [vertices_relabel]
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [left i hi]
  faces a ha := mem_image_of_mem _ ha
  back := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    rw [image_image,image_congr (show Set.EqOn (g ∘ f) id (↑a)
      from fun i hi => left _ (in_vertices ha hi)),image_id]
    exact ha
  place := hp


include e in
theorem positive (r : Polygon D) (hp : Positive D p) : Positive B p' := by
  apply (charts_iff (e.polygon r) p').mpr
  refine ⟨e.valid (hp.valid r),?_⟩
  intro a ha hf
  obtain ⟨i,j,k,rfl,ht⟩ := hf
  apply hp.not_flat r _ (e.back _ ha)
  refine ⟨e.toV i,e.toV j,e.toV k,by simp,?_⟩
  have he : ∀ i ∈ vertices B, p (e.toV i) = p' i := e.rev.place
  rwa [he i (in_vertices ha (by simp)),he j (in_vertices ha (by simp)),
    he k (in_vertices ha (by simp))]
end IsoDisk

theorem relabel_full [Fintype W] [Nonempty W] (D : Complex V) (p : V → Plane)
    (b : Label D ≃ W) :
    ∃ (B : Complex W) (q : W → Plane) (e : IsoDisk D B p q),
      vertices B = univ ∧ ∀ i : Label D, (e.label i).val = b i := by
  let f : V → W := fun i => if h : i ∈ vertices D then b ⟨i,h⟩ else Classical.choice (inferInstance : Nonempty W)
  let g : W → V := fun i => (b.symm i).val
  have hf (i : Label D) : f i.val = b i := by simp [f,i.property]
  have l : ∀ i ∈ vertices D, g (f i) = i := by
    intro i hi
    simp [f,g,hi]
  let e := IsoDisk.of_left (D:=D) (p:=p) (p':=p ∘ g) f g l
    (fun i hi => congrArg p (l i hi))
  refine ⟨_,_,e,?_,hf⟩
  rw [vertices_relabel]
  apply eq_univ_of_forall
  intro j
  exact mem_image.mpr ⟨_,(b.symm j).property,(hf (b.symm j)).trans (b.apply_symm_apply j)⟩
end Oct.Marked
