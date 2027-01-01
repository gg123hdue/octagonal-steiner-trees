import MarkedStar
import Mathlib.Data.Finset.Max
/-!
Geometric stellar subdivision. Replace the coefficient of the new vertex
by its barycentric mass on the old face. On any new simplex some old
coefficient is zero, so the replaced mass is uniquely recoverable.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset

variable {V : Type*} [DecidableEq V] {T : Complex V} {a b s : Finset V}
  {v : V} {p : V → Plane} {w : V → ℝ}

structure Stellar (T : Complex V) (p : V → Plane) (s : Finset V)
    (v : V) (w : V → ℝ) : Prop where
  fresh : v ∉ vertices T
  large : 2 ≤ s.card
  present : ∃ a ∈ T, s ⊆ a
  coeff : w ∈ simplex s
  pos : ∀ i ∈ s, 0 < w i
  coord : evaluate p s w = p v

theorem Stellar.sub (h : Stellar T p s v w) : s ⊆ vertices T := by
  obtain ⟨a,ha,hs⟩ := h.present
  exact hs.trans (in_vertices ha)

theorem Stellar.inside (h : Stellar T p s v w) {i : V} (hi : i ∈ vertices T) : i≠v :=
  fun eq => h.fresh (eq ▸ hi)

theorem Stellar.vertex (h : Stellar T p s v w) :
    vertices (splitAt T s v) = insert v (vertices T) :=
  split_vertices h.large h.present

def merge (v : V) (w y : V → ℝ) (i : V) : ℝ :=
  if i=v then 0 else y i + y v * w i

theorem Stellar.total (h : Stellar T p s v w) (y : V → ℝ) :
    ∑ i ∈ vertices T, merge v w y i = ∑ i ∈ vertices (splitAt T s v), y i := by
  rw [h.vertex,sum_insert h.fresh]
  have eq : ∑ i ∈ vertices T, merge v w y i =
      ∑ i ∈ vertices T, (y i + y v * w i) := by
    exact sum_congr rfl (fun i hi => by simp only [merge,ite_eq_right (h.inside hi)])
  rw [eq,sum_add_distrib,← mul_sum,(simplex_subset h.sub h.coeff).2.2,mul_one,add_comm]

theorem Stellar.value (h : Stellar T p s v w) (y : V → ℝ) :
    evaluate p (vertices T) (merge v w y) = evaluate p (vertices (splitAt T s v)) y := by
  have coord : evaluate p (vertices T) w = p v :=
    (evaluate_subset p h.sub h.coeff).symm.trans h.coord
  apply Plane.ext
  simp only [evaluate,h.vertex,sum_insert h.fresh]
  calc
    _ = ∑ i ∈ vertices T, (y i • (p i).pt + y v • w i • (p i).pt) := by
      apply sum_congr rfl
      intro i hi
      rw [merge,ite_eq_right (h.inside hi),add_smul,mul_smul]
    _ = _ := by
      rw [sum_add_distrib,← Finset.smul_sum,add_comm]
      exact congrArg (fun u : Plane => y v • u.pt + ∑ i ∈ vertices T, y i • (p i).pt) coord

omit [DecidableEq V] in
theorem shrink_simplex {x : V → ℝ} (ab : a ⊆ b) (hx : x ∈ simplex b)
    (zero : ∀ i, i ∉ a → x i=0) : x ∈ simplex a :=
  ⟨hx.1,zero,(sum_subset ab (fun i _ hi => zero i hi)).trans hx.2.2⟩

theorem Stellar.old (h : Stellar T p s v w) (y : Point (splitAt T s v)) :
    merge v w y.val ∈ realization T := by
  have big : merge v w y.val ∈ simplex (vertices T) := by
    have hy := simplex_point y
    refine ⟨fun i => ?_,fun i hi => ?_, (h.total y.val).trans hy.2.2⟩
    · unfold merge
      split
      · exact le_rfl
      · exact add_nonneg (hy.1 _) (mul_nonneg (hy.1 _) (h.coeff.1 _))
    · by_cases he : i=v
      · simp [merge,he]
      · have hn : i ∉ vertices (splitAt T s v) := by simp [h.vertex,hi,he]
        simp [merge,hy.2.1 i hn,h.coeff.2.1 i (fun hs => hi (h.sub hs))]
  obtain ⟨b,hb,hy⟩ := y.property
  obtain ⟨a,ha,hs⟩ := mem_split.mp hb
  refine ⟨a,ha,shrink_simplex (in_vertices ha) big ?_⟩
  intro i hi
  rcases hs with ⟨_,rfl⟩|⟨sub,j,_,rfl⟩
  · have hv : v ∉ b := fun k => h.fresh (in_vertices ha k)
    simp [merge,hy.2.1 i hi,hy.2.1 v hv]
  · by_cases he : i=v
    · simp [merge,he]
    · have hn : i ∉ insert v (a.erase j) := by simp [he,hi]
      simp [merge,hy.2.1 i hn,h.coeff.2.1 i (fun hs => hi (sub hs))]

theorem omitted (y : Point (splitAt T s v)) (hv : v ∉ vertices T) :
    ∃ i ∈ s, y.val i = 0 := by
  obtain ⟨b,hb,hy⟩ := y.property
  obtain ⟨a,ha,hs⟩ := mem_split.mp hb
  rcases hs with ⟨hn,rfl⟩|⟨sub,j,hj,rfl⟩
  · obtain ⟨i,hi,hni⟩ := not_subset.mp hn
    exact ⟨i,hi,hy.2.1 _ hni⟩
  · have hjv : j≠v := fun eq => hv (in_vertices ha (eq ▸ sub hj))
    exact ⟨j,hj,hy.2.1 j (by simp [hjv])⟩

theorem Stellar.share_le (h : Stellar T p s v w) {x y : Point (splitAt T s v)}
    (e : merge v w x.val = merge v w y.val) : x.val v ≤ y.val v := by
  obtain ⟨i,hi,zero⟩ := omitted y h.fresh
  have q := congrFun e i
  simp only [merge,ite_eq_right (h.inside (h.sub hi)),zero,zero_add] at q
  exact le_of_mul_le_mul_right ((le_add_of_nonneg_left ((simplex_point x).1 i)).trans q.le) (h.pos i hi)

theorem Stellar.embedding (h : Stellar T p s v w) (g : Embedded T p) :
    Embedded (splitAt T s v) p := by
  intro x y he
  let X : Point T := ⟨_,h.old x⟩
  let Y : Point T := ⟨_,h.old y⟩
  have eq : X=Y := g ((h.value x.val).trans (he.trans (h.value y.val).symm))
  have em : merge v w x.val = merge v w y.val := congrArg Subtype.val eq
  have ev : x.val v=y.val v := le_antisymm (h.share_le em) (h.share_le em.symm)
  apply Subtype.ext
  funext i
  by_cases hi : i=v
  · rw [hi,ev]
  · have e := congrFun em i
    simp only [merge,ite_eq_right hi,ev,add_left_inj] at e
    exact e

/-- For a point in a split triangle choose its minimum coefficient ratio.
A tie simply puts the point in more than one new closed triangle. -/
theorem Stellar.represent (h : Stellar T p s v w) (ha : a ∈ T) (sub : s ⊆ a)
    {x : V → ℝ} (hx : x ∈ simplex a) :
    ∃ y : Point (splitAt T s v), merge v w y.val = x := by
  have large := h.large
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image (fun i => x i / w i) (card_pos.mp (by omega))
  let t := x j / w j
  have ht : 0 ≤ t := div_nonneg (hx.1 _) (h.pos j hj).le
  let y := fun i => if i=v then t else x i - t * w i
  have eq : merge v w y = x := by
    funext i
    by_cases hi : i=v
    · have hv : v ∉ a := fun he => h.fresh (in_vertices ha he)
      simp [merge,hi,hx.2.1 _ hv]
    · simp [merge,hi,y]
  have nonneg : ∀ i, 0 ≤ y i := by
    intro i
    by_cases hi : i=v
    · simpa [hi,y] using ht
    rw [show y i = x i - t * w i by simp [y,hi]]
    by_cases hs : i ∈ s
    · exact sub_nonneg.mpr ((le_div_iff₀ (h.pos i hs)).mp (hmin _ hs))
    · simpa only [h.coeff.2.1 i hs,mul_zero,sub_zero] using hx.1 i
  have zero : ∀ i, i ∉ insert v (a.erase j) → y i = 0 := by
    intro i hi
    have ne : i ≠ v := fun e => hi (mem_insert.mpr (Or.inl e))
    by_cases e : i=j
    · simp [y,e,t,h.inside (h.sub hj),div_mul_cancel₀ _ (h.pos j hj).ne']
    · have hn : i ∉ a := fun he => hi (mem_insert_of_mem (mem_erase.mpr ⟨e,he⟩))
      simp [y,ne,hx.2.1 i hn,h.coeff.2.1 i (fun hs => hn (sub hs))]
  have hb := split_makes (v:=v) ha sub hj
  have hsum : ∑ i ∈ vertices (splitAt T s v), y i = 1 := by
    rw [← h.total y,eq]
    exact (simplex_subset (in_vertices ha) hx).2.2
  have hbig : y ∈ simplex (vertices (splitAt T s v)) :=
    ⟨nonneg,fun i hi => zero _ (fun k => hi (in_vertices hb k)),hsum⟩
  exact ⟨⟨y,_,hb,shrink_simplex (in_vertices hb) hbig zero⟩,eq⟩

theorem Stellar.region_eq (h : Stellar T p s v w) :
    region (splitAt T s v) p = region T p := by
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨⟨_,h.old y⟩,h.value y.val⟩
  · intro hz
    obtain ⟨a,ha,x,hx,e⟩ := region_cover hz
    by_cases sub : s ⊆ a
    · obtain ⟨y,eq⟩ := h.represent ha sub hx
      refine ⟨y,?_⟩
      rw [develop,← h.value,eq,← evaluate_subset p (in_vertices ha) hx,e]
    · exact hull_region (split_keeps ha sub) ⟨x,hx,e⟩

theorem Embedded.insert_point (g : Embedded T p) (mesh : TriMesh T)
    (located : p v ∈ region T p) (apart : ∀ j ∈ vertices T, p v ≠ p j) :
    ∃ B : Complex V, TriMesh B ∧ Embedded B p ∧
      vertices B = insert v (vertices T) ∧ region B p = region T p := by
  let s := carrier T p (p v)
  have large := carrier_large located apart
  obtain ⟨x,hx,coord⟩ := carrier_rep located
  obtain ⟨a,ha,hit⟩ := region_cover located
  have sub := g.carrier_sub ha hit
  have pos : ∀ i ∈ s, 0 < x i := by
    intro i hi
    obtain ⟨_,y,ey,nz⟩ := mem_carrier.mp hi
    have sub' := sub.trans (in_vertices ha)
    let u : Point T := ⟨x,a,ha,simplex_subset sub hx⟩
    have eu : develop T p u = p v := (evaluate_subset p sub' hx).symm.trans coord
    have ne : x i ≠ 0 := by rw [g (ey.trans eu.symm)] at nz; exact nz
    exact lt_of_le_of_ne (hx.1 _) (Ne.symm ne)
  have h : Stellar T p s v x :=
    ⟨fun hv => apart v hv rfl,large,⟨a,ha,sub⟩,hx,pos,coord⟩
  exact ⟨_,mesh.split h.fresh h.large,h.embedding g,h.vertex,h.region_eq⟩

end Oct.Marked
