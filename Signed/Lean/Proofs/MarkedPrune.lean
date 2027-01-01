import MarkedSpan
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Find

/-!
Delete an unmarked leaf or suppress an unmarked two-valent site.
Parallel edges and loops can be present. We count incident listed edges,
so a loop contributes one, never an extra degree at another site.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked

variable {X : Type*} [DecidableEq X] {d : X → X → ℝ} {A : Finset X}
  {K : List (X × X)} {x : X}

def inc (x : X) (e : X × X) : Prop := x=e.1 ∨ x=e.2

instance incDec (x : X) (e : X × X) : Decidable (inc x e) := by
  unfold inc
  infer_instance

def through (x : X) (K : List (X × X)) := K.filter (fun e => decide (inc x e))

def other (x : X) (e : X × X) := if x=e.1 then e.2 else e.1

theorem Travel.other_dist (h : Travel d) {e : X × X} (a : inc x e) :
    d x (other x e) = d e.1 e.2 := by
  unfold other
  split
  next he => rw [he]
  next he => rw [Or.resolve_left a he,h.sym]

theorem constant_inc {e : X × X} (h : inc x e)
    (P : X → Prop) (z : X) (q : P z ↔ P (other x e)) :
    (if e.1=x then P z else P e.1) ↔ (if e.2=x then P z else P e.2) := by
  by_cases ha : x=e.1
  · by_cases hb : x=e.2
    · simp [← ha,← hb]
    · simpa only [other,ite_eq_left ha,ite_eq_left ha.symm,ite_eq_right (Ne.symm hb)] using q
  · have hb := Or.resolve_left h ha
    simpa [other,ha,← hb,Ne.symm ha] using q.symm

theorem Network.splice (h : Network A K) (hx : x ∉ A) {L H : List (X × X)}
    (z : X) (perm : K.Perm (through x K ++ L))
    (left : ∀ e ∈ L, ¬ inc x e)
    (bridge : ∀ e ∈ through x K, Linked H z (other x e)) : Network A (H ++ L) := by
  intro i hi j hj P hp
  let Q := fun u => if u=x then P z else P u
  have all : ∀ e ∈ through x K ++ L, Q e.1 ↔ Q e.2 := by
    intro e he
    rcases List.mem_append.mp he with ha|ha
    · have a : inc x e := of_decide_eq_true (List.mem_filter.mp ha).2
      exact constant_inc a P z (bridge _ ha P fun f hf => hp f
        (List.mem_append.mpr (Or.inl hf)))
    · have hn := not_or.mp (left _ ha)
      simpa only [Q,ite_eq_right (Ne.symm hn.1),ite_eq_right (Ne.symm hn.2)] using
        hp _ (List.mem_append.mpr (Or.inr ha))
  have hi' : i ≠ x := fun e => hx (e ▸ hi)
  have hj' : j ≠ x := fun e => hx (e ▸ hj)
  simpa only [Q,ite_eq_right hi',ite_eq_right hj'] using (h.perm perm) i hi j hj Q all

theorem Network.shorten (h : Network A K) (g : Travel d) (hx : x ∉ A)
    (mem : x ∈ nodes K) (small : (through x K).length ≤ 2) :
    ∃ L, Network A L ∧ weight d L ≤ weight d K ∧ L.length < K.length := by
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
  have cost := weight_perm d perm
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
      rw [ls] at len cost
      exact ⟨_,join,cost.symm ▸ (show weight d W ≤ weight d (e::W) from
        le_add_of_nonneg_left (g.nn e.1 e.2)),by simp [len]⟩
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
      have le := g.tri (other x e) x (other x f)
      rw [g.sym _ x,g.other_dist a,g.other_dist b] at le
      rw [ls] at len cost
      refine ⟨_,join,?_,by simp [H,len]⟩
      rw [cost]
      change d (other x e) (other x f) + weight d W ≤ d e.1 e.2 + (d f.1 f.2 + weight d W)
      rw [← add_assoc]
      exact add_le_add le le_rfl

theorem count_inc (U : Finset X) (K : List (X × X)) :
    ∑ x ∈ U, (through x K).length ≤ 2 * K.length := by
  induction K with
  | nil => simp [through]
  | cons e K ih =>
    calc
      _ ≤ ∑ x ∈ U, ((through x K).length +
          ((if x=e.1 then 1 else 0) + (if x=e.2 then 1 else 0))) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases a : x=e.1 <;> by_cases b : x=e.2 <;>
          simp only [through,List.filter_cons,decide_eq_true_eq,inc,a,b] <;>
          split_ifs <;> simp_all
      _ ≤ 2 * (e::K).length := by
        have one (i : X) : ∑ x ∈ U, (if x=i then 1 else 0 : ℕ) ≤ 1 := by
          rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
          exact Finset.card_le_one.mpr fun _ h _ k =>
            (Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp k).2.symm
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,List.length_cons]
        have h₁ := one e.1
        have h₂ := one e.2
        omega

theorem Network.reduce (h : Network A K) (g : Travel d) (ha : 2 ≤ A.card) :
    ∃ L, Network A L ∧ weight d L ≤ weight d K ∧
       (nodes L \ A).card ≤ A.card - 2 ∧ L.length ≤ 2 * A.card - 3 := by
  classical
  let F := fun n => ∃ L, Network A L ∧ weight d L ≤ weight d K ∧ L.length=n
  have exists' : ∃ n, F n := ⟨_,K,h,le_rfl,rfl⟩
  obtain ⟨L,join,cost,len⟩ := Nat.find_spec exists'
  have fewest (W : List (X × X)) (hw : Network A W)
      (le : weight d W ≤ weight d L) : L.length ≤ W.length := by
    rw [len]
    exact Nat.find_min' exists' ⟨W,hw,le.trans cost,rfl⟩
  obtain ⟨W,hw,le,span⟩ := join.span g ha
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
      obtain ⟨Z,hz,c,l⟩ := join.shorten g hx' hx (by omega)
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

end Oct.Marked
