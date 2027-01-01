import MotionTiltSelect
import MotionFixed

/-! Rank on a fixed signed tree. The length of the common comparison
level is recovered from the marked price, with the root counted once. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Lattice Oct.Bridge.Rooted Oct.Arbor Filter
open Oct.Extremal (plain cost dev Clear)
open scoped Topology
namespace Oct.Motion.Tilt

variable {M J K : Type} [DecidableEq M] [DecidableEq K]
    [Fintype M] [Fintype J] [Fintype K]
    {T U : Mesh (Labels M K)} {A : Tree M J} {D : Reward T} {d : ℝ}

def level (T : Mesh (Labels M K)) (n : ℕ) (p : Labels M K → XY) : ℝ :=
  price (T.delta n p) (marked M K) / (Fintype.card M : ℝ)

structure Ranked (T U : Mesh (Labels M K)) (n : ℕ) (p : Labels M K → XY) : Prop where
  cells : U.Equilateral n p (level T n p)
  positive : Positive U.faces (dev p)
  retiled : Nonempty (T.Retile U p)

omit [Fintype K] in
theorem level_eq {n : ℕ} {p : Labels M K → XY} {r : ℝ}
    (many : 2 ≤ Fintype.card M)
    (levels : ∀ i j, i ≠ j → bottle (T.delta n p) i j = r) :
    level T n p = r := by
  have c : (marked M K).card = Fintype.card M + 1 := by
    rw [marked,Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_univ,Fintype.card_option]
  have ne : (marked M K).Nonempty := Finset.card_pos.mp (by omega)
  have pos : 0 < (Fintype.card M : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card M)
  rw [level,price,mass_of_level (bottle_ultra (smooth_symm T n p)) ne
      (fun i _ j _ ij => levels i j ij),c,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact mul_div_cancel_left₀ _ pos.ne'

variable (g : Selected A (chosen M K) T D d)

theorem Selected.ranked (many : 2 ≤ Fintype.card M)
    (pos : Positive T.faces (dev g.limit.1))
    (clear : Clear T.faces (anchors T (chosen M K)) g.limit.1)
    (slack : ∀ i, sqLen (g.limit.1 i) < 4)
    (support : ∀ n (z : Layout M J K), z.T = A →
      Positive T.faces (dev z.p) → z.FixedBonus T n (D.smooth n)) :
    IsEmpty K ∧ (g.limit.2.1.2 = 0 ∨ g.limit.2.1.2 = 1) ∧
    ∃ U, ∀ᶠ n in commonLimit, Ranked T U n (g.path n).1 := by
  have high : 1 ≤ Oct.alpha * plain T.faces (anchors T (chosen M K)) g.limit.1 := by
    rw [anchors,plain_eq]
    exact g.exact_price.2.ge
  have layouts := fixed_layout_near g.admissible many pos (exact_cost g.exact_price).ge
    clear high slack g.tends (g.eventually_best.mono fun _ h => h.1)
  have h : ∀ᶠ n in commonLimit, IsEmpty K ∧
      ((g.path n).2.1.2 = 0 ∨ (g.path n).2.1.2 = 1) ∧
      ∃ U, Ranked T U n (g.path n).1 := by
    filter_upwards [layouts,g.eventually_best] with n ass ready
    obtain ⟨z,za,zp,_,zs,one,hp,cap,⟨reg⟩⟩ := ass
    have maximum : z.FixedMaximum T n Oct.alpha (eps n) (D.smooth n) := by
      intro q s l Y adm
      rw [za] at adm
      rw [zp]
      exact ready.2 q ⟨s,l,Y,adm⟩
    obtain ⟨pure,empty,_,U,r,_,cells,levels,_,positive,F,_⟩ :=
      z.fixed_forward T n Oct.alpha (eps n) (D.smooth n) reg hp
        alpha_pos.le (eps_pos n).le many one cap (support n z za hp) maximum
    rw [← zs,← zp]
    exact ⟨empty,pure,U,by rwa [level_eq many levels],positive,F⟩
  obtain ⟨_,empty,_⟩ := h.exists
  have : Finite (Mesh (Labels M K)) := Oct.Extremal.finite_mesh
  refine ⟨empty,?_,select_finite (h.mono fun _ e => e.2.2)⟩
  have closed : IsClosed ({0,1} : Set ℝ) := Set.Finite.isClosed (by simp)
  exact closed.mem_of_tendsto g.tends.snd_nhds.fst_nhds.snd_nhds
    (h.mono fun _ e => e.2.1)

end Oct.Motion.Tilt
