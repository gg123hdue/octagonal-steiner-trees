import BridgeContraction
import BridgeBare
/-! Application of the sharp estimate to actual four-arm fibres. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Collapse
open Oct.Lattice
open Oct.Motion (Colour ray)

open Oct.MST
variable {ι : Type} {t : ℝ} {p : ι → V} {l : ι → ℝ}
def cardinal (w : Bool × Bool) : V :=
  signed w.1 (if w.2 then (0,-1) else (1,0))
theorem to_axes {a : Colour} (g : IsPure t a) :
    ∃ f : V → V, Move f ∧ ∀ w, f (cardinal w)=axis t (rect a w) := by
  obtain ⟨j,z,f,side,ne,_,_,m,e,n,_⟩ := chart (i:=a) g (.inl rfl) true
  have jj : j=2 := side.resolve_left ne
  subst j
  change f (1,0)=ray t a at e
  change f (0,1)= -ray t 2 at n
  have s : f (0,-1)=ray t 2 := by
    rw [show ((0,-1):V)= -((0,1):V) by simp,m.neg,n,neg_neg]
  refine ⟨f,m,?_⟩
  rintro ⟨b,c⟩
  cases b <;> cases c <;> simp only [cardinal,axis,rect,signed,Bool.false_eq_true,
    ite_true,ite_false,m.neg,e,s]

theorem dot_move {f : V → V} (m : Move f) (x y : V) : dot (f x) (f y)=dot x y := by
  obtain ⟨k,b,_,h⟩ := m.frame
  rw [h,h,spin_dot]
  cases b <;> simp [reflect,mirror,dot,add_comm]

theorem cardinal_law (w v : Bool × Bool) (hv : w.2≠v.2)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    dot (a • cardinal w) (b • cardinal v)=0 ∧
    N (a • cardinal w-b • cardinal v)=adjacentLength a b := by
  obtain ⟨s,h⟩ := w
  obtain ⟨t,g⟩ := v
  change h≠g at hv
  cases h <;> cases g <;> try contradiction
  all_goals cases s <;> cases t <;>
    simp [cardinal,signed,dot,N,adjacentLength,abs_of_pos ha,abs_of_pos hb,min_comm,max_comm]

variable {d : ι → ι → ℝ}
namespace Cross
variable (K : Cross t p l)
theorem relation {i j : ι} (side : (K.index i).2≠(K.index j).2) :
    dot (p i-K.centre) (p j-K.centre)=0 ∧ N (p i-p j)=adjacentLength (l i) (l j) := by
  obtain ⟨f,m,e⟩ := to_axes K.pure
  have eq : p i-p j=(p i-K.centre)-(p j-K.centre) := (sub_sub_sub_cancel_right _ _ _).symm
  rw [eq,K.tips,K.tips,←e,←e,←motion_scale m,←motion_scale m,dot_move m,←m.sub,m.norm]
  exact cardinal_law _ _ side _ _ (K.pos i) (K.pos j)
end Cross

namespace Cross
variable [Fintype ι] (K : Cross t p l)

theorem ordered [DecidableEq ι] :
    ∃ X A B C : ι, l X≤l A ∧ l A≤l B ∧ l X≤l C ∧
      (K.index A).2≠(K.index X).2 ∧ (K.index B).2≠(K.index X).2 ∧
      (K.index C).2≠(K.index A).2 ∧ (K.index C).2≠(K.index B).2 ∧
      Finset.univ={C,B,A,X} ∧ (∑ i,l i) = l X + l A + l B + l C := by
  let idx := K.index
  have n : (Finset.univ : Finset ι).Nonempty :=
    ⟨idx.symm (false,false),Finset.mem_univ _⟩
  obtain ⟨X,_,low⟩ := Finset.univ.exists_min_image l n
  let b := (idx X).1
  let c := (idx X).2
  let C := idx.symm (!b,c)
  let A := idx.symm (b,!c)
  let B := idx.symm (!b,!c)
  have x : idx X=(b,c) := rfl
  have y : idx C=(!b,c) := idx.apply_symm_apply _
  have z : idx A=(b,!c) := idx.apply_symm_apply _
  have w : idx B=(!b,!c) := idx.apply_symm_apply _
  have eq : Finset.univ={C,B,A,X} := by
    ext v
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    have q : idx v=(!b,c) ∨ idx v=(!b,!c) ∨ idx v=(b,!c) ∨ idx v=(b,c) := by
      generalize idx v=u
      obtain ⟨i,j⟩ := u
      cases i <;> cases j <;> cases b <;> cases c <;> decide
    rw [←x,←y,←z,←w] at q
    exact q.imp (fun v => idx.injective v) (fun g => g.imp (fun v => idx.injective v)
      (fun h => h.imp (fun v => idx.injective v) (fun v => idx.injective v)))
  have sum : (∑ i,l i) = l X+l A+l B+l C := by
    have e := Equiv.sum_comp idx.symm l
    rw [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool] at e
    have u : idx.symm (b,c)=X := idx.symm_apply_apply _
    rw [←e]
    change _=l X+l (idx.symm (b,!c))+l (idx.symm (!b,!c))+l (idx.symm (!b,c))
    rw [←u]
    cases b <;> cases c <;> simp only [Bool.not_true,Bool.not_false] <;> ac_rfl
  have a₁ : (idx A).2≠(idx X).2 := by rw [z,x];simp
  have b₁ : (idx B).2≠(idx X).2 := by rw [w,x];simp
  have a₂ : (idx C).2≠(idx A).2 := by rw [y,z];simp
  have b₂ : (idx C).2≠(idx B).2 := by rw [y,w];simp
  rcases le_total (l A) (l B) with e|e
  · exact ⟨X,A,B,C,low A (Finset.mem_univ _),e,low C (Finset.mem_univ _),
      a₁,b₁,a₂,b₂,eq,sum⟩
  · refine ⟨X,B,A,C,low B (Finset.mem_univ _),e,low C (Finset.mem_univ _),
      b₁,a₁,b₂,a₂,?_,by linarith⟩
    rw [eq,Finset.insert_comm B A]

theorem realized [DecidableEq ι] (sym : ∀ i j,d i j=d j i)
    (axial : ∀ i j,d i j≤l i+l j)
    (radial : ∀ i j,dot (p i-K.centre) (p j-K.centre)=0 →
      Radial d i j (l i) (l j) (N (p i-p j))) :
    ∃ X A B C : ι, (∑ i,l i)=l X+l A+l B+l C ∧ Finset.univ={C,B,A,X} ∧
      CrossBound (mass (bottle d) Finset.univ) (l X) (l A) (l B) (l C) := by
  obtain ⟨X,A,B,C,h1,h2,h3,ax,bx,ca,_,eq,sum⟩ := K.ordered
  have side {i j : ι} (h : (K.index i).2≠(K.index j).2) :
      Radial d i j (l i) (l j) (adjacentLength (l i) (l j)) := by
    obtain ⟨v,w⟩ := K.relation h
    rw [←w]
    exact radial i j v
  refine ⟨X,A,B,C,sum,eq,?_⟩
  rw [eq]
  exact radial_cross sym (K.pos X) h1 h2 h3 (side ax) (side bx)
    (by rw [sym C X];exact axial X C) (side ca)

theorem estimate [DecidableEq ι] (sym : ∀ i j,d i j=d j i)
    (axial : ∀ i j,d i j≤l i+l j)
    (radial : ∀ i j,dot (p i-K.centre) (p j-K.centre)=0 →
      Radial d i j (l i) (l j) (N (p i-p j))) :
    (4-r)*mass (bottle d) Finset.univ≤3*∑ i,l i ∧
      Oct.alpha*mass (bottle d) Finset.univ<∑ i,l i := by
  obtain ⟨X,A,B,C,sum,_,h⟩ := K.realized sym axial radial
  rw [sum]
  exact ⟨h.sharp,h.strict⟩
end Cross

end Oct.Bridge.Collapse
