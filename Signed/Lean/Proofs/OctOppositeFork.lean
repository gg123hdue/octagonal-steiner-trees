import OctOppositeArm

/-! At a three-ray junction its unique orthogonal pair identifies
the opposite principal direction from the set of germs alone. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical

structure Fork (d f g : ℝ × ℝ) : Prop where
  nd : N d = 1
  nf : N f = 1
  ng : N g = 1
  df : d ≠ f
  dg : d ≠ g
  fg : f ≠ g
  gap : d ≠ -f
  gap' : d ≠ -g
  ortho : dot f g = 0
  side : dot d f ≠ 0
  side' : dot d g ≠ 0

theorem move_dot {M : V → V} (m : Move M) (x y : V) : dot (M x) (M y) = dot x y := by
  have a := m.euclidean x
  have b := m.euclidean y
  have c := m.euclidean (x+y)
  rw [m.add_eq] at c
  simp only [sqLen,dot,Prod.fst_add,Prod.snd_add] at a b c ⊢
  linarith only [a,b,c]

theorem fork_model {M : V → V} (m : Move M) :
    Fork (M (0,-1)) (M (-u,u)) (M (u,u)) := by
  obtain ⟨_,_,l,_⟩ := m.inverse
  have sep {x y : V} (ne : x ≠ y) : M x ≠ M y := fun e => ne (l.injective e)
  constructor
  · rw [m.norm]; norm_num [N]
  · rw [m.norm]; simp [N,abs_of_pos u_pos,q,u]; nlinarith only [r_sq]
  · rw [m.norm]; simp [N,abs_of_pos u_pos,q,u]; nlinarith only [r_sq]
  · apply sep; intro e; have t := congrArg Prod.fst e; dsimp at t; linarith [u_pos]
  · apply sep; intro e; have t := congrArg Prod.fst e; dsimp at t; linarith [u_pos]
  · apply sep; intro e; have t := congrArg Prod.fst e; dsimp at t; linarith [u_pos]
  · rw [← m.neg]; apply sep; intro e; have t := congrArg Prod.fst e
    simp only [Prod.fst_neg] at t; linarith [u_pos]
  · rw [← m.neg]; apply sep; intro e; have t := congrArg Prod.fst e
    simp only [Prod.fst_neg] at t; linarith [u_pos]
  · rw [move_dot m];simp [dot]
  · rw [move_dot m];simp [dot,u_pos.ne']
  · rw [move_dot m];simp [dot,u_pos.ne']

theorem Fork.align {d f g d' f' g' : ℝ × ℝ} (a : Fork d f g) (b : Fork d' f' g')
    (sub : ∀ v, (v=d ∨ v=f ∨ v=g) → (v=d' ∨ v=f' ∨ v=g')) :
    d=d' ∧ ((f=f' ∧ g=g') ∨ (f=g' ∧ g=f')) := by
  have hd := sub d (.inl rfl)
  have hf := sub f (.inr (.inl rfl))
  have hg := sub g (.inr (.inr rfl))
  have t := a.ortho
  have t' : dot g f = 0 := by rw [← t];unfold dot;ring
  have u := b.side
  have v := b.side'
  have hi := a.df
  have hj := a.dg
  have hk := a.fg
  grind

end Oct.Recover
#print axioms Oct.Recover.fork_model
#print axioms Oct.Recover.Fork.align
