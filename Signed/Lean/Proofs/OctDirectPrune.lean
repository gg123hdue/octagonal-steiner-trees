import MarkedMinimum

/-! Simultaneous pruning for all travel costs. We keep the witnesses in
MarkedSpan and MarkedPrune independent of the metric. In particular,
a Euclidean secondary cost only needs the triangle inequality. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
variable {X : Type*} {A B U : Finset X}
  {K L W : List (X × X)} {x : X}

def Shortcut (L K : List (X × X)) : Prop :=
  ∀ d : X → X → ℝ, Travel d → weight d L ≤ weight d K

theorem Shortcut.refl (K : List (X × X)) : Shortcut K K := fun _ _ => le_rfl

theorem Shortcut.trans (h : Shortcut W L) (g : Shortcut L K) : Shortcut W K :=
  fun d a => (h d a).trans (g d a)

variable [DecidableEq X]

theorem Reaches.trim_all {K : List (X × X)} {B : Finset X} (h : Reaches B A K)
    (bu : B ⊆ U) (ku : nodes K ⊆ U) :
    ∃ L, Reaches B A L ∧ Shortcut L K ∧ L.length + B.card ≤ U.card ∧
      ∃ R, K.Perm (L++R) := by
  by_cases ab : A ⊆ B
  · exact ⟨[],fun _ hp _ _ hz => hp _ (ab hz),fun _ d0 => d0.nonneg K,
      by simpa using Finset.card_le_card bu,K,List.Perm.refl _⟩
  have cross : ∃ e ∈ K, ¬ (e.1 ∈ B ↔ e.2 ∈ B) := by
    by_contra! hn
    exact ab (fun _ hz => h (· ∈ B) (fun _ hb => hb) hn _ hz)
  obtain ⟨e,he,diff⟩ := cross
  obtain ⟨v,vout,vin,e1,e2,more⟩ : ∃ v ∉ B, v ∈ U ∧
      e.1 ∈ insert v B ∧ e.2 ∈ insert v B ∧ ∀ P : X → Prop,
      (∀ z ∈ B, P z) → (P e.1 ↔ P e.2) → P v := by
    by_cases hx : e.1 ∈ B
    · exact ⟨e.2,fun hy => diff (iff_of_true hx hy),ku (touches _ he).2,
        Finset.mem_insert_of_mem hx,Finset.mem_insert_self _ _,fun _ hp eq => eq.mp (hp _ hx)⟩
    · have hy : e.2 ∈ B := by_contra fun hn => diff (iff_of_false hx hn)
      exact ⟨e.1,hx,ku (touches _ he).1,Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem hy,fun _ hp eq => eq.mpr (hp _ hy)⟩
  have perm := List.perm_cons_erase he
  have shorter : (K.erase e).length < K.length := by
    have q := perm.length_eq
    simp only [List.length_cons] at q
    omega
  have sub : nodes (K.erase e) ⊆ U := by
    intro i hi
    obtain ⟨f,hf,eq⟩ := mem_nodes.mp hi
    exact ku (mem_nodes.mpr ⟨f,perm.mem_iff.mpr (List.mem_cons_of_mem _ hf),eq⟩)
  have next : Reaches (insert v B) A (K.erase e) := by
    intro P hp hm
    apply h P (fun z hz => hp _ (Finset.mem_insert_of_mem hz))
    intro f hf
    rcases List.mem_cons.mp (perm.mem_iff.mp hf) with eq|u
    · rw [eq]
      exact iff_of_true (hp _ e1) (hp _ e2)
    · exact hm f u
  obtain ⟨L,g,w,b,R,rem⟩ := Reaches.trim_all next (Finset.insert_subset vin bu) sub
  refine ⟨e::L,?_,?_,?_,R,perm.trans (List.Perm.cons _ rem)⟩
  · intro P hp hm
    refine g P ?_ (fun f hf => hm f (List.mem_cons_of_mem _ hf))
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact more P hp (hm e List.mem_cons_self)
    · exact hp _ hx
  · intro d _h
    rw [weight_perm d perm,weight_cons,weight_cons]
    exact add_le_add le_rfl (w d _h)
  · rw [Finset.card_insert_of_notMem vout] at b
    rw [List.length_cons]
    omega
termination_by K.length

theorem Network.span_with_remainder (h : Network A K) (ha : 2 ≤ A.card) :
    ∃ L, Network A L ∧ Shortcut L K ∧ L.length + 1 ≤ (nodes K).card ∧
      ∃ R, K.Perm (L++R) := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have sub : {x} ⊆ nodes K := Finset.singleton_subset_iff.mpr (mem_nodes.mpr (h.in_nodes ha hx))
  have reach : Reaches {x} A K := fun P hp he y hy =>
    (h _ hx _ hy P he).mp (hp _ (Finset.mem_singleton_self _))
  obtain ⟨L,g,w,b,R,rem⟩ := reach.trim_all sub (Finset.Subset.refl _)
  exact ⟨L,g.single,w,by simpa using b,R,rem⟩

theorem Network.span_all (h : Network A K) (ha : 2 ≤ A.card) :
    ∃ L, Network A L ∧ Shortcut L K ∧ L.length + 1 ≤ (nodes K).card := by
  obtain ⟨L,g,w,b,_⟩ := h.span_with_remainder ha
  exact ⟨L,g,w,b⟩

theorem Network.shorten_all (h : Network A K) (hx : x ∉ A)
    (mem : x ∈ nodes K) (small : (through x K).length ≤ 2) :
    ∃ L, Network A L ∧ Shortcut L K ∧ L.length < K.length := by
  let W := K.filter (fun e => !(decide (inc x e)))
  have perm : K.Perm (through x K ++ W) :=
    (List.filter_append_perm (fun e => decide (inc x e)) K).symm
  have left : ∀ e ∈ W, ¬ inc x e := by
    intro e he
    simpa using (List.mem_filter.mp he).2
  have incidence : ∀ e ∈ through x K, inc x e := by
    intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  have len := perm.length_eq
  cases ls : through x K with
  | nil =>
    obtain ⟨e,he,a⟩ := mem_nodes.mp mem
    have : e ∈ through x K := List.mem_filter.mpr ⟨he,decide_eq_true a⟩
    simp [ls] at this
  | cons e es =>
    cases es with
    | nil =>
      have join : Network A ([] ++ W) := by
        apply h.splice hx (other x e) perm left
        intro q hq
        rw [ls,List.mem_singleton] at hq
        subst q
        exact fun _ _ => Iff.rfl
      rw [ls] at len
      refine ⟨_,join,?_,by simp [len]⟩
      intro d g
      rw [weight_perm d perm,ls]
      exact le_add_of_nonneg_left (g.nn e.1 e.2)
    | cons f fs =>
      have nil : fs=[] := by simpa [ls] using small
      subst fs
      let H := [(other x e,other x f)]
      have join : Network A (H ++ W) := by
        apply h.splice hx (other x e) perm left
        intro q hq
        simp [ls] at hq
        rcases hq with rfl|rfl
        · exact fun _ _ => Iff.rfl
        · exact linked_edge List.mem_cons_self
      have a := incidence e (by simp [ls])
      have b := incidence f (by simp [ls])
      rw [ls] at len
      refine ⟨_,join,?_,by simp [H,len]⟩
      intro d g
      have le := g.tri (other x e) x (other x f)
      rw [g.sym _ x,g.other_dist a,g.other_dist b] at le
      rw [weight_perm d perm,ls]
      change d (other x e) (other x f) + weight d W ≤ d e.1 e.2 + (d f.1 f.2 + weight d W)
      rw [← add_assoc]
      exact add_le_add le le_rfl

theorem Network.reduce_all (h : Network A K) (ha : 2 ≤ A.card) :
    ∃ L, Network A L ∧ Shortcut L K ∧
       (nodes L \ A).card ≤ A.card - 2 ∧ L.length ≤ 2 * A.card - 3 := by
  classical
  let F := fun n => ∃ L, Network A L ∧ Shortcut L K ∧ L.length=n
  have exists' : ∃ n, F n := ⟨_,K,h,Shortcut.refl _,rfl⟩
  obtain ⟨L,join,cost,len⟩ := Nat.find_spec exists'
  have fewest (W : List (X × X)) (hw : Network A W)
      (le : Shortcut W L) : L.length ≤ W.length := by
    rw [len]
    exact Nat.find_min' exists' ⟨W,hw,le.trans cost,rfl⟩
  obtain ⟨W,hw,le,span⟩ := join.span_all ha
  have nodes_ge : L.length + 1 ≤ (nodes L).card := by
    have := fewest W hw le
    omega
  have lower (x : X) (hx : x ∈ nodes L) :
      3 ≤ (through x L).length + (if x ∈ A then 2 else 0) := by
    by_cases hx' : x ∈ A
    · obtain ⟨e,he,a⟩ := mem_nodes.mp hx
      have hit : e ∈ through x L := List.mem_filter.mpr ⟨he,decide_eq_true a⟩
      have := List.length_pos_of_mem hit
      rw [ite_eq_left hx']
      omega
    · rw [ite_eq_right hx',Nat.add_zero]
      by_contra! lt
      obtain ⟨Z,hz,c,l⟩ := join.shorten_all hx' hx (by omega)
      exact (not_le.mpr l) (fewest Z hz c)
  have sub : A ⊆ nodes L := fun _ hm => mem_nodes.mpr (join.in_nodes ha hm)
  have marks : ∑ x ∈ nodes L, (if x ∈ A then 2 else 0 : ℕ) = A.card * 2 := by
    rw [← Finset.sum_filter]
    have eq : (nodes L).filter (· ∈ A) = A := by
      ext i
      simp only [Finset.mem_filter]
      exact and_iff_right_of_imp (fun hi => sub hi)
    rw [eq]
    simp
  have total : ∑ _ ∈ nodes L, (3:ℕ) ≤
      ∑ x ∈ nodes L, ((through x L).length + (if x ∈ A then 2 else 0)) :=
    Finset.sum_le_sum lower
  rw [Finset.sum_add_distrib,marks,Finset.sum_const,smul_eq_mul] at total
  have deg := count_inc (nodes L) L
  refine ⟨L,join,cost,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset sub]
    omega
  · omega



omit [DecidableEq X] in
theorem Network.pad_all (h : Network A K) (x : X) (n : ℕ) :
    ∃ L, Network A L ∧ Shortcut L K ∧ L.length = n + K.length := by
  induction n with
  | zero => exact ⟨K,h,Shortcut.refl _,by simp⟩
  | succ n ih =>
    obtain ⟨W,join,cost,len⟩ := ih
    refine ⟨(x,x)::W,?_,?_,?_⟩
    · exact fun _ hi _ hj => (join _ hi _ hj).mono fun _ he => List.mem_cons_of_mem _ he
    · intro d g
      simpa only [weight_cons,g.refl,zero_add] using cost d g
    · simp [len,Nat.add_right_comm]

theorem Network.fixed_all (h : Network A K) (ha : 2 ≤ A.card) :
    ∃ u ∈ feasible A (2*A.card-3), Shortcut (List.ofFn u) K := by
  obtain ⟨L,hL,cost,_,bound⟩ := h.reduce_all ha
  obtain ⟨x,_⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨W,w,c,b⟩ := hL.pad_all x (2*A.card-3-L.length)
  have len : W.length = 2*A.card-3 := by omega
  have hit : ∃ u ∈ feasible A W.length, Shortcut (List.ofFn u) K :=
    ⟨W.get,by simpa [feasible,List.ofFn_get] using w,
      by simpa [List.ofFn_get] using c.trans cost⟩
  rw [len] at hit
  exact hit

end Oct.Marked

#print axioms Oct.Marked.Network.fixed_all
