import OctSymmetry
import OctCritical
/-! Formal reduction of the marked octagonal problem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset
open scoped Classical


open Oct.Lattice
variable {V : Type} [DecidableEq V] {D : Complex V} {f : Vec → Vec}
  {x : V → Vec} {s : Finset (Label D)}

theorem swappable {a b : Finset (V × V)} (h : Disjoint a b) :
    Disjoint (a.image Prod.swap) (b.image Prod.swap) := by
  rw [Finset.disjoint_left] at h ⊢
  intro e ea eb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ea
  obtain ⟨j,hj,e⟩ := mem_image.mp eb
  have eq : j=i := by simpa using congrArg Prod.swap e
  exact h hi (eq ▸ hj)

theorem flip_arrows (i j k : V) :
    (arrows i j k).image Prod.swap = arrows j i k := by
  simp only [arrows,image_insert,image_singleton,Prod.swap_prod_mk]
  ext x
  simp only [mem_insert,mem_singleton]
  tauto

theorem valid_move (hf : Move f) (v : Valid D (dev x)) :
    Valid D (dev (f ∘ x)) := by
  induction hf with
  | base => exact v
  | @rot g _ ih =>
    obtain ⟨O,h⟩ := ih
    refine ⟨O,⟨fun t ht => ?_,h.separate⟩⟩
    obtain ⟨i,j,k,c,e,z⟩ := h.order t ht
    refine ⟨i,j,k,c,e,?_⟩
    simp only [Marked.turn,dev,Function.comp_apply,← cw_sub,cw_det] at z ⊢
    exact z
  | @ref g _ ih =>
    obtain ⟨O,h⟩ := ih
    refine ⟨fun t => (O t).image Prod.swap,⟨fun t ht => ?_,
      fun t ht b hb ne => swappable (h.separate t ht b hb ne)⟩⟩
    obtain ⟨i,j,k,c,e,z⟩ := h.order t ht
    refine ⟨j,i,k,c.trans (insert_comm ..),?_,?_⟩
    · rw [e,flip_arrows]
    · rw [Marked.turn_rev]
      have eq (a b : Vec) : det (mirror a) (mirror b) = -det a b := by
        simp [mirror,det]
      simp only [Marked.turn,dev,Function.comp_apply,← mirror_move.sub,eq,neg_neg] at z ⊢
      exact z

theorem valid_iff (hf : Move f) : Valid D (dev (f ∘ x)) ↔ Valid D (dev x) := by
  obtain ⟨g,hg,e,_⟩ := hf.inverse
  refine ⟨fun v => ?_,valid_move hf⟩
  have a := valid_move hg v
  rwa [show g ∘ f ∘ x = x from funext fun i => e _] at a

theorem develop_move (hf : Move f) (x : V → Vec) (z : Point D) :
    (develop D (dev (f ∘ x)) z).pt = f (develop D (dev x) z).pt := by
  simp only [develop,evaluate,dev,Function.comp_apply]
  generalize vertices D = u
  induction u using Finset.induction_on with
  | empty => simp [hf.zero_eq]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,ih,hf.add_eq,hf.scalar]

theorem intrinsic_eq {X I A C : Type*} [PseudoMetricSpace A] [PseudoMetricSpace C]
    {b : I → Set X} {p : X → A} {q : X → C} {i j : X} (h : Joined b p i j)
    (e : ∀ u v, dist (q u) (q v) = dist (p u) (p v)) :
    intrinsic b q i j = intrinsic b p i j := by
  exact le_antisymm
    ((h.rescale q zero_lt_one (fun u v => by rw [e,one_mul])).trans_eq (one_mul _))
    (((h.changeDev q).rescale p zero_lt_one (fun u v => by rw [e,one_mul])).trans_eq (one_mul _))

theorem path_move (hf : Move f) (h : Polygon D) (x : V → Vec) :
    pathDist D (dev (f ∘ x)) = pathDist D (dev x) := by
  funext i j
  refine intrinsic_eq (h.joined _ i j) ?_
  intro u v
  rw [Plane.dist_def,Plane.dist_def,develop_move hf,develop_move hf,← hf.sub,hf.norm]

theorem cost_move (hf : Move f) (h : Polygon D) (s : Finset (Label D)) (x : V → Vec) :
    cost D s (f ∘ x) = cost D s x := by
  unfold cost markedS
  rw [path_move hf h]

theorem wire_move (hf : Move f) (h : Polygon D) (j : ℕ) (x : V → Vec) :
    wire D (dev (f ∘ x)) (Rounded.ofPlane j) = wire D (dev x) (Rounded.ofPlane j) := by
  funext a b
  let z := Rounded.ofPlane j ∘ develop D (dev x)
  refine intrinsic_eq ((joined h x a b).changeDev z) ?_
  intro u v
  simp only [Function.comp_apply,Rounded.dist_def,develop_move hf,← hf.sub,hf.smooth]

theorem charge_move (hf : Move f) (h : Polygon D) (s : Finset (Label D)) (j : ℕ)
    (x : V → Vec) : charge D s j (f ∘ x) = charge D s j x := by
  unfold charge
  rw [wire_move hf h]

theorem det_move (hf : Move f) (x y : Vec) :
    det (f x) (f y) = 0 ↔ det x y = 0 := by
  induction hf with
  | base => rfl
  | rot _ ih => rw [cw_det];exact ih
  | ref _ ih =>
    have eq (a b : Vec) : det (mirror a) (mirror b) = -det a b := by
      simp [mirror,det]
    rw [eq,neg_eq_zero]
    exact ih

theorem positive_move (hf : Move f) (h : Polygon D) (r : Positive D (dev x)) :
    Positive D (dev (f ∘ x)) := by
  refine (charts_iff h _).mpr ⟨valid_move hf (r.valid h),?_⟩
  rintro a ha ⟨i,j,k,e,eq⟩
  apply r.not_flat h a ha
  refine ⟨i,j,k,e,?_⟩
  simp only [Marked.turn,dev,Function.comp_apply,← hf.sub,det_move hf] at eq ⊢
  exact eq

omit [DecidableEq V] in
theorem energy_move [Fintype V] (hf : Move f) (x : V → Vec) : energy (f ∘ x) = energy x :=
  sum_congr rfl fun _ _ => hf.euclidean _

end Oct.Extremal
