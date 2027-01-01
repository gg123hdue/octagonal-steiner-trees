import OctLatticeEars

/-!
Four units per oriented face allocated to its three corners.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset
variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {W : V → V → ℕ} {i j k a b c : V}

theorem Left.cyclic (h : Regular D p) (u : Left D p i j k) (v : Left D p a b c)
    (eq : ({i,j,k} : Finset V) = {a,b,c}) :
    (a=i ∧ b=j ∧ c=k) ∨ (a=j ∧ b=k ∧ c=i) ∨ (a=k ∧ b=i ∧ c=j) := by
  rcases reorder (h.size _ u.1) rfl eq with w|w|w|w|w|w
  · exact Or.inl w
  · exact Or.inr (Or.inl w)
  · exact Or.inr (Or.inr w)
  · rw [w.1,w.2.1,w.2.2] at v
    exact (u.not_rev v).elim
  · rw [w.1,w.2.1,w.2.2] at v
    exact (u.not_rev v.rotate.rotate).elim
  · rw [w.1,w.2.1,w.2.2] at v
    exact (u.not_rev v.rotate).elim

def allocate (W : V → V → ℕ) (i j k x : V) :=
  (if x=i then W i j else 0) + (if x=j then W j k else 0) + (if x=k then W k i else 0)

theorem allocate_sum (h : Regular D p) (u : Left D p i j k) (W : V → V → ℕ) :
    ∑ x ∈ vertices D, allocate W i j k x = W i j + W j k + W k i := by
  have hi := (h.side u).src
  have hj := (h.side u.rotate).src
  have hk := (h.side u.rotate.rotate).src
  simp [allocate,sum_add_distrib,hi,hj,hk]

theorem allocate_at (h : Regular D p) (u : Left D p i j k) (v : Left D p a b c)
    (eq : ({i,j,k} : Finset V) = {a,b,c}) (W : V → V → ℕ) :
    allocate W i j k a = W a b := by
  obtain ⟨hij,hik,hjk⟩ := three_distinct (h.size _ u.1) rfl
  rcases u.cyclic h v eq with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp [allocate,hij,hik,hjk,hij.symm,hik.symm,hjk.symm]

theorem oriented_face (h : Regular D p) {f : Finset V} (hf : f ∈ D) :
    ∃ i j k, f = {i,j,k} ∧ Left D p i j k := by
  obtain ⟨i,j,k,_,_,_,rfl⟩ := card_eq_three.mp (h.size f hf)
  rcases h.choose_order hf with a|a
  · exact ⟨i,j,k,rfl,a⟩
  · exact ⟨j,i,k,insert_comm _ _ _,a⟩

theorem allocation (h : Regular D p)
    (wt : ∀ i j k, Left D p i j k → W i j + W j k + W k i = 4) :
    ∃ φ : Finset V → V → ℕ,
      (∀ f ∈ D, ∑ x ∈ vertices D, φ f x = 4) ∧
      ∀ i j k, Left D p i j k → φ {i,j,k} i = W i j := by
  classical
  have aux (f : Finset V) : ∃ g : V → ℕ, f ∈ D →
      (∑ x ∈ vertices D, g x = 4) ∧
      ∀ i j k, Left D p i j k → f = {i,j,k} → g i = W i j := by
    by_cases hf : f ∈ D
    · obtain ⟨i,j,k,rfl,u⟩ := oriented_face h hf
      exact ⟨allocate W i j k,fun _ => ⟨(allocate_sum h u W).trans (wt _ _ _ u),
        fun _ _ _ v eq => allocate_at h u v eq W⟩⟩
    · exact ⟨fun _ => 0,fun g => (hf g).elim⟩
  choose φ hφ using aux
  exact ⟨φ,fun f hf => (hφ f hf).1,fun i j k u => (hφ _ u.1).2 i j k u rfl⟩

def fanWeight (f : V → ℕ) : List V → ℕ
  | [] => 0
  | [_] => 0
  | x::y::l => f x + fanWeight f (y::l)

/-- The star need not be complete for the upper bound. No triangle
can pay twice at the same vertex of a list without repetitions. -/
theorem fanWeight_le (h : Regular D p) {φ : Finset V → V → ℕ}
    (pay : ∀ x y z, Left D p x y z → φ {x,y,z} x = W x y)
    {x : V} {l : List V} (nd : l.Nodup)
    (step : ∀ i j, Consec l i j → Left D p x i j) {B : Complex V}
    (cov : ∀ i j, Consec l i j → ({x,i,j} : Finset V) ∈ B) :
    fanWeight (W x) l ≤ ∑ f ∈ B, φ f x := by
  induction l generalizing B with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons j l =>
      have u : Consec (i::j::l) i j := ⟨[],l,rfl⟩
      have f := step _ _ u
      have g := cov _ _ u
      have nx : i ≠ x := (h.side f).1.symm
      obtain ⟨hi,nd⟩ := List.nodup_cons.mp nd
      have lift (a b : V) (hb : Consec (j::l) a b) : Consec (i::j::l) a b :=
        Consec.cons_iff.mpr (Or.inr hb)
      have cover (a b : V) (hb : Consec (j::l) a b) :
          ({x,a,b} : Finset V) ∈ B.erase {x,i,j} := by
        refine mem_erase.mpr ⟨?_,cov _ _ (lift a b hb)⟩
        intro e
        have he : i ∈ ({x,a,b} : Finset V) := by rw [e]; simp
        simp only [mem_insert,mem_singleton] at he
        rcases he with q|q|q
        · exact nx q
        · exact hi (q.symm ▸ hb.first)
        · exact hi (q.symm ▸ hb.second)
      have rest := ih nd (fun a b hb => step _ _ (lift a b hb)) cover
      rw [fanWeight,← add_sum_erase B (fun a => φ a x) g]
      rw [pay _ _ _ f]
      exact Nat.add_le_add le_rfl rest

theorem total_weight_le (h : Regular D p)
    (wt : ∀ i j k, Left D p i j k → W i j + W j k + W k i = 4)
    (l : V → List V) (stars : ∀ x ∈ vertices D, Star D p x (l x)) :
    ∑ x ∈ vertices D, fanWeight (W x) (l x) ≤ 4*D.card := by
  obtain ⟨φ,hφ,pay⟩ := allocation h wt
  have each (x : V) (hx : x ∈ vertices D) :
      fanWeight (W x) (l x) ≤ ∑ f ∈ D, φ f x := by
    have s := stars x hx
    exact fanWeight_le h pay s.nd (fun i j g => (s.face _ _).mp g)
      (fun i j g => ((s.face _ _).mp g).1)
  apply le_trans (sum_le_sum each)
  rw [sum_comm]
  have e : (∑ f ∈ D, ∑ x ∈ vertices D, φ f x) = ∑ _ ∈ D, (4:ℕ) := sum_congr rfl hφ
  rw [e]
  simp [Nat.mul_comm]

end
end Oct.Lattice
