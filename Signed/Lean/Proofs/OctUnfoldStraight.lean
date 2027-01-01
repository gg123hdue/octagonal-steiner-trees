import OctUnfoldOrder

/-! Similarities carry the re-rooted tree into the triangulation domain. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Oct.Unfold
open Oct.Lattice Oct.Marked Oct.Direct Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K L R : Net} {P : List Plane} {x y : Plane}

variable {c : ℝ} {w : Plane → Plane} {I : Type} [Fintype I] {f : I → Plane}

theorem through (h : Live s K) (n : y ∈ neighbours K x) (out : x ∉ s)
    (pc : 0 < c) (sc : ∀ a b, dist (w a) (w b) = c * dist a b)
    (inj : Function.Injective w) {z : Plane} (hz : z ∈ s)
    (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : line (w x) (w y) t ≠ w z := by
  intro eq
  have pos : 0 < t := ht.1.lt_of_ne (by
    intro e
    rw [←e,line_zero] at eq
    exact out ((inj eq).symm ▸ hz))
  have dst : 0 < dist (w x) (w y) := dist_pos.mpr (inj.ne (fun e => h.noLoop x (e.symm ▸ n)))
  have a := line_dist (w x) (w y) 0 t
  have b := line_dist (w x) (w y) t 1
  rw [line_zero,eq,zero_sub,abs_neg,abs_of_pos pos] at a
  rw [line_one,eq,abs_of_neg (sub_neg.mpr ht.2)] at b
  have lt : dist x z < dist x y := by
    apply lt_of_mul_lt_mul_left _ pc.le
    rw [←sc,←sc,a]
    exact mul_lt_of_lt_one_left dst ht.2
  have rt : dist z y < dist x y := by
    apply lt_of_mul_lt_mul_left _ pc.le
    rw [←sc,←sc,b]
    exact mul_lt_of_lt_one_left dst (by linarith)
  rcases mem_neighbours.mp n with he|he
  · exact h.least.no_mark he hz lt rt
  · exact h.least.no_mark he hz
      (by simpa only [dist_comm y z,dist_comm y x] using rt)
      (by simpa only [dist_comm z x,dist_comm y x] using lt)

theorem grow_map (h : PlaneTree P L) (w : Plane → Plane) :
    PlaneTree (P.map w) (push w L) := by
  induction h with
  | root => exact .root _
  | grow _ atx y ih => exact .grow ih (List.mem_map_of_mem atx) (w y)

theorem straight (h : Live s K) (many : 2 ≤ s.card) (ord : Span s K) (pc : 0 < c)
    (sc : ∀ a b, dist (w a) (w b) = c * dist a b)
    (inj : Function.Injective w) (distinct : Function.Injective f) (sites : univ.image f = s) :
    ∃ P L, Straight (w ∘ f) P L ∧ P.Nodup ∧ (∀ x ∈ nodes K, w x ∈ P) ∧
      ∀ e ∈ K, w e.2 ∈ neighbours L (w e.1) := by
  obtain ⟨P,L,tree,ds,all,used,covered⟩ := ord
  have name (i : I) : f i ∈ s := sites ▸ mem_image_of_mem f (mem_univ i)
  refine ⟨P.map w,push w L,⟨grow_map tree w,inj.comp distinct,
    fun i => List.mem_map_of_mem (all _ (h.marks many (name i))),?_⟩,
    ds.map inj,fun _ hx => List.mem_map_of_mem (all _ hx),?_⟩
  · intro e he t ht i
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨out,n⟩ := used _ ha
    exact through h n out pc sc inj (name i) t ht
  · intro e he
    rcases mem_neighbours.mp (covered e he) with a|a
    · exact mem_neighbours.mpr (.inl (List.mem_map.mpr ⟨_,a,rfl⟩))
    · exact mem_neighbours.mpr (.inr (List.mem_map.mpr ⟨_,a,rfl⟩))

end Oct.Unfold

#print axioms Oct.Unfold.straight
