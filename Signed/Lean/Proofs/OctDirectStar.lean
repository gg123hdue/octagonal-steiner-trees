import OctDirectStarFrame

/-! A four-star can have neither a trivalent nor a four-valent free neighbour.
All expressions use the true displacements in the original plane. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Lattice Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
variable {O E a b i j : Plane} {A B : Finset Plane} {T : V → V} {P Q : V} {ε : ℝ}

def TripodDelta (H : V → ℝ) (O E a : Plane) (B : Finset Plane) (P Q : V) :=
  H (a.pt-O.pt-P) - H (a.pt-O.pt) + H P +
    (H (E.pt-O.pt+Q-P) - H (E.pt-O.pt)) +
    ∑ i ∈ B.erase O, (H (i.pt-E.pt-Q) - H (i.pt-E.pt))

/-- The final term pays for the new connector to E, where the other arms remain. -/
def CrossDelta (H : V → ℝ) (O E a b : Plane) (P Q : V) :=
  H (a.pt-O.pt-P) - H (a.pt-O.pt) + H P +
    (H (E.pt-O.pt+Q-P) - H (E.pt-O.pt)) +
    (H (b.pt-E.pt-Q) - H (b.pt-E.pt)) + H Q

private theorem pull_tripod (H : V → ℝ) (m : Move T) (pres : ∀ x, H (T x) = H x)
    (east : T (E.pt-O.pt) = (N (E.pt-O.pt),0)) (arms : B.erase O = {i,j}) (ne : i ≠ j)
    (a : Plane) (P Q : V) :
    TripodDelta H O E a B P Q = DeltaCross H (N (E.pt-O.pt)) (T (a.pt-O.pt))
      (T (i.pt-E.pt)) (T (j.pt-E.pt)) (T P) (T Q) := by
  unfold TripodDelta DeltaCross
  rw [arms,sum_insert (by simp [ne]),sum_singleton,← east,
    ← m.sub,← m.sub (i.pt-E.pt),← m.sub (j.pt-E.pt),← m.add_eq,← m.sub]
  simp only [pres]
  ring

private theorem pull_cross (m : Move T) (east : T (E.pt-O.pt) = (N (E.pt-O.pt),0))
    (a b : Plane) (P Q : V) :
    CrossDelta N O E a b P Q = DeltaCross N (N (E.pt-O.pt)) (T (a.pt-O.pt))
      (T (b.pt-E.pt)) 0 (T P) (T Q) := by
  unfold CrossDelta DeltaCross
  rw [← east,← m.sub,← m.sub (b.pt-E.pt),← m.add_eq,← m.sub,zero_sub,N_neg]
  simp only [m.norm,N_zero]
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

theorem star_tripod (oa : StarOK O A) (eb : StarOK E B) (oe : E ∈ A) (eo : O ∈ B)
    (ca : A.card = 4) (cb : B.card = 3) (heps : 0 < ε) :
    ∃ a ∈ A.erase E, ∃ P Q : V, N P < ε ∧ N Q < ε ∧
      (TripodDelta N O E a B P Q < 0 ∨
       (TripodDelta N O E a B P Q = 0 ∧ TripodDelta Eucl O E a B P Q < 0)) := by
  obtain ⟨T,m,east,⟨n,mn,en⟩,⟨s,ms,es⟩⟩ := oa.frame oe ca
  obtain ⟨i,j,ne,arms⟩ := card_eq_two.mp (show (B.erase O).card = 2 by rw [card_erase_of_mem eo,cb])
  have mi : i ∈ B.erase O := by rw [arms];simp
  have mj : j ∈ B.erase O := by rw [arms];simp
  have ci := eb.pos (mem_of_mem_erase mi)
  have cj := eb.pos (mem_of_mem_erase mj)
  obtain ⟨U,p,q',alt,hp,hq,g⟩ := neighbor_move (oa.pos oe)
    (oa.pos (mem_of_mem_erase mn)) (oa.pos (mem_of_mem_erase ms))
    ((m.norm _).trans_gt ci) ((m.norm _).trans_gt cj)
    (forward_arm eb eo m east mi) (forward_arm eb eo m east mj)
    (eb.obtuse (mem_of_mem_erase mi) (mem_of_mem_erase mj) ne m) heps
  obtain ⟨a,ma,k⟩ : ∃ a ∈ A.erase E, T (a.pt-O.pt) = U := by
    rcases alt with rfl|rfl
    · exact ⟨_,mn,en⟩
    exact ⟨_,ms,es⟩
  obtain ⟨G,mG,_,back⟩ := m.inverse
  refine ⟨a,ma,G p,G q',(mG.norm _).trans_lt hp,(mG.norm _).trans_lt hq,?_⟩
  have eu (x : V) : Eucl (T x) = Eucl x := by rw [Eucl,Eucl,Select.moved_dot m]
  rw [pull_tripod N m m.norm east arms ne,pull_tripod Eucl m eu east arms ne,k,back,back]
  exact g

theorem star_cross (oa : StarOK O A) (eb : StarOK E B) (oe : E ∈ A) (eo : O ∈ B)
    (ca : A.card = 4) (cb : B.card = 4) (heps : 0 < ε) :
    ∃ a ∈ A.erase E, ∃ b ∈ B.erase O, ∃ P Q : V, N P < ε ∧ N Q < ε ∧
      CrossDelta N O E a b P Q < 0 := by
  obtain ⟨T,m,east,⟨a,ma,n⟩,_⟩ := oa.frame oe ca
  obtain ⟨b,mb,u⟩ := eb.back_north eo cb m east
  obtain ⟨p,q',hp,hq,g⟩ := two_cross_move (oa.pos oe) (oa.pos (mem_of_mem_erase ma))
    (eb.pos (mem_of_mem_erase mb)) heps
  obtain ⟨G,mG,_,back⟩ := m.inverse
  refine ⟨a,ma,b,mb,G p,G q',(mG.norm _).trans_lt hp,(mG.norm _).trans_lt hq,?_⟩
  rw [pull_cross m east,n,u,back,back]
  exact g

end Oct.Direct

#print axioms Oct.Direct.star_tripod
#print axioms Oct.Direct.star_cross
