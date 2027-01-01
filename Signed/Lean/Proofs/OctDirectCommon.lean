import OctDirectPolar
import OctDirectMix
import OctSide
import OctSymmetry

/-! Different primary rays exposed by the same force, including the two endpoints of its side. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Lattice
local notation "V" => (ℝ × ℝ)
variable {x y f : V}

private theorem corner (a : Select.Unit x f) (b : Select.Unit y f) (ne : x ≠ y) :
    ∃ T : V → V, Move T ∧ T f = (-q,-1) := by
  obtain ⟨p,T,hp,m,e⟩ := normalize_vector a.unit
  have first := a.moves m
  rw [e] at first
  obtain ⟨one,bnd,side⟩ := Select.side_anchor hp first
  have either : (T f).2 = q ∨ (T f).2 = -q := by
    rcases hp.1.eq_or_lt with z|pos
    · subst p
      have other := b.moves m
      have value := other.value
      simp only [dot,one,one_mul] at value
      have nonzero : (T y).2 ≠ 0 := by
        intro bad
        rw [bad,mul_zero,add_zero] at value
        obtain ⟨_,_,undo,_⟩ := m.inverse
        apply ne
        apply undo.injective
        rw [e]
        ext <;> simp [A,value,bad]
      have k := N_major_x (T y)
      rw [other.unit] at k
      have lim : |(T f).2| = q := by
        apply le_antisymm bnd
        by_contra! fail
        have h := mul_lt_mul_of_pos_right fail (abs_pos.mpr nonzero)
        rw [← abs_mul] at h
        linarith only [h,value,k,le_abs_self (T y).1,le_abs_self ((T f).2*(T y).2)]
      exact eq_or_eq_neg_of_abs_eq lim
    exact .inl (side pos)
  rcases either with h|h
  · exact ⟨_,mirror_move.comp m,by simp [mirror,one,h]⟩
  exact ⟨_,mirror_move.comp (flipY_move.comp m),by
    simp [mirror,one,h]⟩

theorem exposed_mix (a : Select.Unit x (-q,-1)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = mixRay t := by
  have val := a.value
  simp only [dot,neg_one_mul] at val
  have low := N_major_y x
  have high := N_major_x x
  rw [a.unit] at low high
  have l : x.1 ≤ 0 := by
    by_contra! pos
    linarith only [mul_pos q_pos pos,val,low,neg_le_abs x.2,mul_nonneg q_nn (abs_nonneg x.1)]
  have d : x.2 ≤ x.1 := by
    by_contra! bad
    linarith only [val,high,neg_le_abs x.1,mul_le_mul_of_nonneg_left (neg_le_abs x.2) q_nn,
      mul_lt_mul_of_pos_right q_lt (sub_pos.mpr bad)]
  have small : -x.1 ≤ u := by
    apply le_of_mul_le_mul_left _ (by linarith [r_lo] : 0 < r)
    rw [ru,← one_add_q]
    linarith
  let t := -x.1/u
  have e : t*u = -x.1 := div_mul_cancel₀ _ u_pos.ne'
  refine ⟨t,div_nonneg (neg_nonneg.mpr l) u_pos.le,(div_le_one u_pos).mpr small,?_⟩
  ext <;> simp only [mixRay]
  · linarith only [e]
  rw [← Motion.q_mul_u]
  linarith only [congrArg (fun a => q*a) e,val]

variable {X Y F : Fin 3 → V} {i j : Fin 3}

theorem common_frame (bal : PolarTriple F)
    (first : ∀ k, Select.Unit (X k) (F k)) (second : ∀ k, Select.Unit (Y k) (F k))
    (distinct : X i ≠ Y i) :
    ∃ (T : V → V) (t t' : ℝ), Move T ∧ 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧
      t ≠ t' ∧ T (X i) = mixRay t ∧ T (Y i) = mixRay t' ∧
      ∀ j, j ≠ i → X j = Y j ∧ (T (X j) = (1,0) ∨ T (X j) = (-u,u)) := by
  obtain ⟨T,m,eq⟩ := corner (first i) (second i) distinct
  obtain ⟨_,_,back,_⟩ := m.inverse
  have a := (first i).moves m
  have b := (second i).moves m
  rw [eq] at a b
  obtain ⟨t,ht,ht1,tx⟩ := exposed_mix a
  obtain ⟨t',ht',ht1',ty⟩ := exposed_mix b
  refine ⟨T,t,t',m,ht,ht1,ht',ht1',fun e =>
    distinct (back.injective (by rw [tx,ty,e])),tx,ty,?_⟩
  obtain ⟨_,_,_,g,h,tri,ran⟩ := bal.pivot i
  have moved := tri.moves m
  rw [eq] at moved
  intro j ne
  have qj : F j ∈ ({F i,g,h} : Set V) := ran ▸ Set.mem_range_self j
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at qj
  have alt : T (F j) = (1,q^2) ∨ T (F j) = (r-2,2*q) := by
    rcases moved.force_rigid Select.canonical with ⟨a₁,a₂⟩|⟨a₁,a₂⟩ <;>
      rcases qj.resolve_left (fun e => ne (bal.injective e)) with e|e <;> rw [e] <;> simp [a₁,a₂]
  have p := (first j).moves m
  have v := (second j).moves m
  rcases alt with e|e <;> rw [e] at p v
  · exact ⟨back.injective ((Select.east p).trans (Select.east v).symm),.inl (Select.east p)⟩
  exact ⟨back.injective ((Select.northwest p).trans (Select.northwest v).symm),.inr (Select.northwest p)⟩

theorem common_other (bal : PolarTriple F)
    (first : ∀ k, Select.Unit (X k) (F k)) (second : ∀ k, Select.Unit (Y k) (F k))
    (distinct : X i ≠ Y i) (ne : j ≠ i) : X j = Y j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,other⟩ := common_frame bal first second distinct
  exact (other j ne).1

/-- The transfer acts on the original, unnormalized arms in the original frame. -/
theorem common_exchange (bal : PolarTriple F)
    (first : ∀ k, Select.Unit (X k) (F k)) (second : ∀ k, Select.Unit (Y k) (F k))
    (distinct : X i ≠ Y i) (ne : j ≠ i) {s w ε : ℝ}
    (hs : 0 < s) (hw : 0 < w) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < |δ| ∧ |δ| < ε ∧
      N (s • X i + δ • X j) + N (w • Y i - δ • X j) = N (s • X i) + N (w • Y i) ∧
      Eucl (s • X i + δ • X j) + Eucl (w • Y i - δ • X j) < Eucl (s • X i) + Eucl (w • Y i) := by
  obtain ⟨T,t,t',m,a,b,c,d,neq,tx,ty,other⟩ := common_frame bal first second distinct
  obtain ⟨δ,hd,hε,cost,less⟩ := mix_exchange a b c d hs hw neq (other j ne).2 he
  have eu (x : V) : Eucl (T x) = Eucl x := by rw [Eucl,Eucl,Select.moved_dot m]
  refine ⟨δ,hd,hε,?_,?_⟩
  · rw [← m.norm (_+_),← m.norm (_-_),← m.norm (s • X i),← m.norm (w • Y i),
      m.add_eq,m.sub,m.scalar,m.scalar,m.scalar,tx,ty]
    exact cost
  rw [← eu (_+_),← eu (_-_),← eu (s • X i),← eu (w • Y i),
    m.add_eq,m.sub,m.scalar,m.scalar,m.scalar,tx,ty]
  exact less

end Oct.Direct

#print axioms Oct.Direct.common_frame
#print axioms Oct.Direct.common_other
#print axioms Oct.Direct.common_exchange
