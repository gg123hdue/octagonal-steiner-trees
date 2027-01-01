import MarkedFeasible
import MarkedPrune
import MarkedMetric
import Mathlib.Topology.Order.Compact

/-!
Attainment and quantitative stability of the full Steiner infimum, over
all finite connected networks with arbitrary free sites. No compactness
or finiteness hypothesis on an externally chosen list of tree types.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked

variable {X : Type*} {d d' : X → X → ℝ} {A : Finset X} {K : List (X × X)}

def netCosts (d : X → X → ℝ) (A : Finset X) : Set ℝ :=
  {c | ∃ K, Network A K ∧ weight d K = c}

def steiner (d : X → X → ℝ) (A : Finset X) := sInf (netCosts d A)

theorem exists_network (A : Finset X) : ∃ K, Network A K := by
  rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨[],by simp [Network]⟩
  let K := A.toList.map fun i => (x,i)
  have link (i : X) (hi : i ∈ A) : Linked K x i :=
    linked_edge (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩)
  exact ⟨K,fun _ hi _ hj => (link _ hi).symm.trans (link _ hj)⟩

theorem steiner_le (g : Travel d) (h : Network A K) :
    steiner d A ≤ weight d K := by
  apply csInf_le _ (show weight d K ∈ netCosts d A from ⟨K,h,rfl⟩)
  exact ⟨0,by rintro _ ⟨W,_,rfl⟩; exact g.nonneg W⟩

theorem Travel.pad (g : Travel d) (h : Network A K) (x : X) (n : ℕ) :
    ∃ L, Network A L ∧ weight d L = weight d K ∧ L.length = n + K.length := by
  induction n with
  | zero => exact ⟨K,h,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨W,join,cost,len⟩ := ih
    refine ⟨(x,x)::W,?_,?_,?_⟩
    · exact fun _ hi _ hj => (join _ hi _ hj).mono fun _ he => List.mem_cons_of_mem _ he
    · simp [weight_cons,g.refl,cost]
    · simp [len,Nat.add_right_comm]

theorem Network.fixed (h : Network A K) (g : Travel d) (ha : 2 ≤ A.card) :
    ∃ u ∈ feasible A (2*A.card-3), weight d (List.ofFn u) ≤ weight d K := by
  classical
  obtain ⟨L,hL,cost,_,bound⟩ := h.reduce g ha
  obtain ⟨x,_⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨W,w,c,b⟩ := g.pad hL x (2*A.card-3-L.length)
  have len : W.length = 2*A.card-3 := by omega
  have hit : ∃ u ∈ feasible A W.length, weight d (List.ofFn u) ≤ weight d K :=
    ⟨W.get,by simpa [feasible,List.ofFn_get] using w,
      by simpa [List.ofFn_get] using c.le.trans cost⟩
  rw [len] at hit
  exact hit

theorem network_min [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (g : Travel d) (cont : Continuous (fun z : X × X => d z.1 z.2)) (A : Finset X) :
    ∃ K, Network A K ∧ weight d K = steiner d A ∧ K.length ≤ 2*A.card-3 := by
  have result (K : List (X × X)) (h : Network A K) (len : K.length ≤ 2*A.card-3)
      (best : ∀ W, Network A W → weight d K ≤ weight d W) :
      Network A K ∧ weight d K = steiner d A ∧ K.length ≤ 2*A.card-3 := by
    refine ⟨h,le_antisymm ?_ (steiner_le g h),len⟩
    apply le_csInf (show (netCosts d A).Nonempty from ⟨_,K,h,rfl⟩)
    rintro _ ⟨W,join,rfl⟩
    exact best W join
  by_cases ha : 2 ≤ A.card
  · let n := 2*A.card-3
    let S := feasible A n
    let F := fun u : Fin n → X × X => weight d (List.ofFn u)
    have compact : IsCompact S := (closed_feasible A _).isCompact
    obtain ⟨W,w⟩ := exists_network A
    obtain ⟨u,hu,_⟩ := w.fixed g ha
    have cf : Continuous F := continuous_weight cont
      (fun i (v : Fin n → X × X) => v i) (fun _ => continuous_apply _)
    obtain ⟨z,hz,best⟩ := compact.exists_isMinOn ⟨u,hu⟩ cf.continuousOn
    refine ⟨List.ofFn z,result _ hz (by simp [n]) ?_⟩
    intro L join
    obtain ⟨v,hv,c⟩ := join.fixed g ha
    exact (best hv).trans c
  · have h : Network A [] := by
      intro x hx y hy
      exact linked_nil.mpr (Finset.card_le_one.mp (by omega) x hx y hy)
    exact ⟨[],result _ h (Nat.zero_le _) (fun W _ => g.nonneg W)⟩

theorem weight_move {ε : ℝ} (h : ∀ x y, d' x y ≤ d x y + ε) (K : List (X × X)) :
    weight d' K ≤ weight d K + K.length * ε := by
  induction K with
  | nil => simp [weight_nil]
  | cons e K ih =>
    rw [weight_cons,weight_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [h e.1 e.2]

theorem steiner_move [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (g : Travel d) (g' : Travel d') (cont : Continuous (fun z : X × X => d z.1 z.2))
    {ε : ℝ} (ep : 0 ≤ ε) (h : ∀ x y, d' x y ≤ d x y + ε) (A : Finset X) :
    steiner d' A ≤ steiner d A + ((2*A.card-3 : ℕ) : ℝ) * ε := by
  obtain ⟨K,join,cost,len⟩ := network_min g cont A
  apply (steiner_le g' join).trans
  rw [← cost]
  exact (weight_move h K).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) ep))

variable {V : Type*} [DecidableEq V] {D : Complex V} {p p' : V → Plane}

theorem Polygon.travel (g : Polygon D) (p : V → Plane) : Travel (pathDist D p) :=
  ⟨intrinsic_self _ _,fun _ _ => (g.joined p _ _).comm,
   fun _ _ => (g.joined p _ _).nonneg,
   fun i j k => (g.joined p i j).triangle (g.joined p j k)⟩

theorem Polygon.steiner_min (g : Polygon D) (p : V → Plane) (A : Finset (Point D)) :
    ∃ K, Network A K ∧ weight (pathDist D p) K = steiner (pathDist D p) A ∧
      K.length ≤ 2*A.card-3 :=
  network_min (g.travel p) (g.continuous p) A

theorem Polygon.steiner_motion (g : Polygon D) {ε : ℝ} (ep : 0 ≤ ε)
    (h : ∀ i ∈ vertices D, dist (p i) (p' i) ≤ ε) (A : Finset (Point D)) :
    |steiner (pathDist D p') A - steiner (pathDist D p) A| ≤
      ((2*A.card-3 : ℕ) : ℝ) * (2 * D.card * ε) := by
  have nonneg : 0 ≤ 2 * (D.card:ℝ) * ε := by positivity
  have up := steiner_move (g.travel p) (g.travel p') (g.continuous p) nonneg
    (fun i j => by linarith [(abs_le.mp (g.perturb h i j)).2]) A
  have dn := steiner_move (g.travel p') (g.travel p) (g.continuous p') nonneg
    (fun i j => by linarith [(abs_le.mp (g.perturb h i j)).1]) A
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Oct.Marked
