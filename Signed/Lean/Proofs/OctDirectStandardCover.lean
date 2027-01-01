import OctDirectStandardTrace

/-! The positive-edge drawing of any primary minimizer is an exact block drawing. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Finset Motion.PlaneLift
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K L : Net} {x : Plane}

private theorem shorter (h : Live s K) (out : x ∉ s)
    (mem : x ∈ nodes K) (small : (through x K).length ≤ 2)
    (eq : weight chord K = weight dist K) :
    ∃ W, Chosen dist chord s W ∧ drawing W = drawing K ∧ W.length < K.length := by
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
      have join : Network s ([] ++ W) := by
        apply h.spans.splice out (other x e) perm left
        intro q hq
        rw [ls,List.mem_singleton] at hq
        subst q
        exact fun _ _ => Iff.rfl
      have le := h.primary.trans_le (steiner_le travel join)
      rw [weight_perm dist perm,ls,List.cons_append,List.nil_append,weight_cons] at le
      have pos := dist_pos.mpr (h.distinct (List.mem_filter.mp
        (show e ∈ through x K by simp [ls])).1)
      linarith
    | cons f fs =>
      have nil : fs=[] := by simpa [ls] using small
      subst fs
      let H := [(other x e,other x f)]
      have join : Network s (H ++ W) := by
        apply h.spans.splice out (other x e) perm left
        intro q hq
        simp [ls] at hq
        rcases hq with rfl|rfl
        · exact fun _ _ => Iff.rfl
        exact linked_edge List.mem_cons_self
      have a := incidence e (by simp [ls])
      have b := incidence f (by simp [ls])
      rw [ls] at len
      have short : Shortcut (H++W) K := by
        intro d g
        have le := g.tri (other x e) x (other x f)
        rw [g.sym _ x,g.other_dist a,g.other_dist b] at le
        rw [weight_perm d perm,ls]
        change d (other x e) (other x f) + weight d W ≤ d e.1 e.2 + (d f.1 f.2 + weight d W)
        rw [← add_assoc]
        exact add_le_add le le_rfl
      have picked := h.toChosen.transfer travel chord_travel join short
      have both := picked.primary.trans h.primary.symm
      rw [weight_perm dist perm,ls] at both
      change dist (other x e) (other x f) + weight dist W =
        dist e.1 e.2 + (dist f.1 f.2 + weight dist W) at both
      rw [← add_assoc,add_left_inj,← travel.other_dist a,← travel.other_dist b,dist_comm x (other x e)] at both
      have unloop {a : Plane × Plane} (mem : a ∈ through x K) (incd : inc x a) : x ≠ other x a :=
        dist_pos.mp ((travel.other_dist incd).symm ▸ dist_pos.mpr (h.distinct (List.mem_filter.mp mem).1))
      have xe := unloop (a:=e) (by simp [ls]) a
      have xf := unloop (a:=f) (by simp [ls]) b
      have cost := chord_of_weight_eq
        (show weight chord (H++W) = weight dist (H++W) by
          have hi := h.secondary _ join picked.primary
          rw [eq,h.primary,← picked.primary] at hi
          exact le_antisymm (weight_chord_le _) hi)
        (show (other x e,other x f) ∈ H++W from List.mem_cons_self)
      have split := wire_cut xe.symm xf both cost
      refine ⟨_,picked,?_,by simp [H,len]⟩
      rw [drawing_perm perm,ls]
      change drawing ((other x e,other x f)::W) = drawing (e::f::W)
      rw [drawing_cons,drawing_cons e,drawing_cons f,wire_inc a,wire_inc b,
        wire_rev (other x f) x,← Set.union_assoc,split]

theorem primary_prune (rule : FullRule) (many : 2 ≤ s.card) (attain : Exact s)
    (net : Network s K) (price : weight dist K = steiner dist s) :
    ∃ W, Pruned s W ∧ drawing W = drawing K := by
  obtain ⟨chosen,_,_⟩ := standard_primary rule many attain net price
  let F := fun n => ∃ W : Net, Chosen dist chord s W ∧ drawing W = drawing K ∧ W.length = n
  have ex : ∃ n, F n := ⟨_,K,chosen,rfl,rfl⟩
  obtain ⟨W,h,actual,len⟩ := Nat.find_spec ex
  have few (Z : Net) (k : Chosen dist chord s Z) (same : drawing Z = drawing W) : W.length ≤ Z.length := by
    rw [len]
    exact Nat.find_min' ex ⟨Z,k,same.trans actual,rfl⟩
  have live : Live s W := by
    refine ⟨h,?_⟩
    intro e he loop
    have pm := List.perm_cons_erase he
    have alt : Network s (W.erase e) := by
      intro x hx y hy P hp
      apply (h.spans.perm pm) x hx y hy P
      intro f hf
      rcases List.mem_cons.mp hf with rfl | m
      · rw [loop]
      exact hp _ m
    have short : Shortcut (W.erase e) W := fun d g => by
      rw [weight_perm d pm,weight_cons,loop,g.refl,zero_add]
    have same : drawing (W.erase e) = drawing W := by
      rw [drawing_perm pm,drawing_cons]
      have empty : wire e.1 e.2 = ∅ := by ext;simp [wire,loop]
      rw [empty,Set.empty_union]
    have lo := few _ (h.transfer travel chord_travel alt short) same
    have hi := pm.length_eq
    rw [List.length_cons] at hi
    omega
  refine ⟨W,⟨live,?_⟩,actual⟩
  intro x hx out
  rw [live.degree]
  by_contra! small
  have good := (standard_primary rule many attain h.spans h.primary).2.1
  obtain ⟨Z,k,same,lt⟩ := shorter live out hx (by omega) good
  exact lt.not_ge (few _ k same)

private theorem rods_ne (P : List Block) : ∀ ⦃e⦄, e ∈ P.flatMap Block.rods → e.1 ≠ e.2 := by
  intro e he
  obtain ⟨a,_,edge⟩ := List.mem_flatMap.mp he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp edge
  intro eq
  have same := a.inj (show a.place f.1 = a.place f.2 from eq)
  have len : dist f.1 f.2 ∈ Six.rods.map (fun u => dist u.1 u.2) :=
    List.mem_map.mpr ⟨f,hf,rfl⟩
  rw [Model.check_lengths,same,dist_self] at len
  simp only [List.mem_cons,List.not_mem_nil,or_false] at len
  rcases len with c|c|c|c|c|c|c|c|c <;> linarith [r_lo]

theorem primary_drawing (rule : FullRule) (many : 2 ≤ s.card) (attain : Exact s)
    (net : Network s K) (price : weight dist K = steiner dist s) :
    ∃ A P, Layout s A P ∧ drawing K = Plane.chords.trace (P.flatMap Block.rods) := by
  obtain ⟨W,pr,eq⟩ := primary_prune rule many attain net price
  obtain ⟨A,P,g,d⟩ := (pruned_standard rule many attain pr).drawing_eq
  exact ⟨_,_,g,eq.symm.trans (d.trans (drawing_trace (rods_ne _)))⟩

theorem primary_trace (rule : FullRule) (many : 2 ≤ s.card) (attain : Exact s)
    (net : Network s K) (price : weight dist K = steiner dist s)
    (distinct : ∀ ⦃e⦄, e ∈ K → e.1 ≠ e.2) :
    ∃ A P, Layout s A P ∧ Plane.chords.trace K = Plane.chords.trace (P.flatMap Block.rods) := by
  rw [← drawing_trace distinct]
  exact primary_drawing rule many attain net price

end Oct.Direct

#print axioms Oct.Direct.primary_prune
#print axioms Oct.Direct.primary_drawing
#print axioms Oct.Direct.primary_trace
