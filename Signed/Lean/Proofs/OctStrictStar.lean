import OctStrictNeighbor
import OctDirectStar

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Direct.Tie
open Oct.Lattice Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
variable {O E a b i j : Plane} {A B : Finset Plane} {T : V → V} {P Q : V} {ε : ℝ}
private theorem pull_tripod (H F : V → ℝ) (m : Move T) (pres : ∀ x, F (T x) = H x)
    (east : T (E.pt-O.pt) = (N (E.pt-O.pt),0)) (arms : B.erase O = {i,j}) (ne : i ≠ j)
    (a : Plane) (P Q : V) :
    TripodDelta H O E a B P Q = DeltaCross F (N (E.pt-O.pt)) (T (a.pt-O.pt))
      (T (i.pt-E.pt)) (T (j.pt-E.pt)) (T P) (T Q) := by
  unfold TripodDelta DeltaCross
  rw [arms,sum_insert (by simp [ne]),sum_singleton,← east,
    ← m.sub,← m.sub (i.pt-E.pt),← m.sub (j.pt-E.pt),← m.add_eq,← m.sub]
  simp only [pres]
  ring

private theorem forward_arm (h : StarOK E B) (eo : O ∈ B) (m : Move T)
    (east : T (E.pt-O.pt) = (N (E.pt-O.pt),0)) (hi : i ∈ B.erase O) :
    0 ≤ (T (i.pt-E.pt)).1 := by
  have w := m.neg (E.pt-O.pt)
  rw [neg_sub,east] at w
  have dot' := h.obtuse eo (mem_of_mem_erase hi) (mem_erase.mp hi).1.symm m
  rw [w] at dot'
  simp only [dot,Prod.fst_neg,Prod.snd_neg,neg_zero,zero_mul,add_zero,neg_mul,neg_nonpos] at dot'
  have p : 0 < N (E.pt-O.pt) := by rw [N_sub_comm];exact h.pos eo
  exact nonneg_of_mul_nonneg_right dot' p

theorem strong_tripod {F : V → ℝ} (cost : StrictCost F) (oa : StarOK O A) (eb : StarOK E B) (oe : E ∈ A) (eo : O ∈ B)
    (ca : A.card = 4) (cb : B.card = 3) (heps : 0 < ε) :
    ∃ a ∈ A.erase E, ∃ P Q : V, N P < ε ∧ N Q < ε ∧
      (TripodDelta N O E a B P Q < 0 ∨
       (TripodDelta N O E a B P Q = 0 ∧ TripodDelta F O E a B P Q < 0)) := by
  obtain ⟨T,m,east,⟨n,mn,en⟩,⟨s,ms,es⟩⟩ := oa.frame oe ca
  obtain ⟨i,j,ne,arms⟩ := card_eq_two.mp (show (B.erase O).card = 2 by rw [card_erase_of_mem eo,cb])
  have mi : i ∈ B.erase O := by rw [arms];simp
  have mj : j ∈ B.erase O := by rw [arms];simp
  have ci := eb.pos (mem_of_mem_erase mi)
  have cj := eb.pos (mem_of_mem_erase mj)
  obtain ⟨U,p,q',alt,hp,hq,g⟩ := strong_neighbor (oa.pos oe)
    (oa.pos (mem_of_mem_erase mn)) (oa.pos (mem_of_mem_erase ms))
    ((m.norm _).trans_gt ci) ((m.norm _).trans_gt cj)
    (forward_arm eb eo m east mi) (forward_arm eb eo m east mj)
    (eb.obtuse (mem_of_mem_erase mi) (mem_of_mem_erase mj) ne m) heps
  obtain ⟨a,ma,k⟩ : ∃ a ∈ A.erase E, T (a.pt-O.pt) = U := by
    rcases alt with rfl|rfl
    · exact ⟨_,mn,en⟩
    exact ⟨_,ms,es⟩
  obtain ⟨G,mG,left,back⟩ := m.inverse
  refine ⟨a,ma,G p,G q',(mG.norm _).trans_lt hp,(mG.norm _).trans_lt hq,?_⟩
  have eu (x : V) : (F ∘ G) (T x) = F x := by simp only [Function.comp_apply,left x]
  rw [pull_tripod N N m m.norm east arms ne,pull_tripod F (F ∘ G) m eu east arms ne,k,back,back]
  rcases g with shorter|⟨eq,drop⟩
  · exact .inl shorter
  exact .inr ⟨eq,drop (cost.change_frame mG)⟩

end Oct.Direct.Tie
#print axioms Oct.Direct.Tie.strong_tripod
