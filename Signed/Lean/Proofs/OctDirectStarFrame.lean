import OctPlane
import OctDirectNeighbor

/-! Cross frames anchored on a prescribed edge of the neighbour set. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Lattice Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
variable {O E i j : Plane} {A B : Finset Plane} {T : V → V}

structure StarOK (O : Plane) (A : Finset Plane) : Prop where
  noLoop : O ∉ A
  pair : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ z : V,
    N (i.pt-O.pt) + N (j.pt-O.pt) ≤ N (i.pt-O.pt-z) + N (j.pt-O.pt-z) + N z

def armDir (O i : Plane) : V := (N (i.pt-O.pt))⁻¹ • (i.pt-O.pt)

namespace StarOK

theorem pos (h : StarOK O A) (hi : i ∈ A) : 0 < N (i.pt-O.pt) := by
  apply (N_pos_iff _).mpr
  intro eq
  exact h.noLoop ((Plane.ext (sub_eq_zero.mp eq)) ▸ hi)

theorem unit (h : StarOK O A) (hi : i ∈ A) : N (armDir O i) = 1 := by
  rw [armDir,N_smul,abs_of_pos (inv_pos.mpr (h.pos hi)),inv_mul_cancel₀ (h.pos hi).ne']

theorem scale (h : StarOK O A) (hi : i ∈ A) : N (i.pt-O.pt) • armDir O i = i.pt-O.pt := by
  rw [armDir,smul_inv_smul₀ (h.pos hi).ne']

theorem compatible (h : StarOK O A) (hi : i ∈ A) (hj : j ∈ A) (ne : i ≠ j) :
    Compatible (armDir O i) (armDir O j) :=
  pair_test (h.unit hi) (h.unit hj) (h.pos hi) (h.pos hj)
    (by rw [h.scale hi,h.scale hj]; exact h.pair _ hi _ hj ne)

theorem obtuse (h : StarOK O A) (hi : i ∈ A) (hj : j ∈ A) (ne : i ≠ j)
    (m : Move T) : dot (T (i.pt-O.pt)) (T (j.pt-O.pt)) ≤ 0 := by
  rw [Select.moved_dot m]
  have b := (h.compatible hi hj ne).dot_le
  have rule (s t : ℝ) (x y : V) : dot (s • x) (t • y) = s*t*dot x y := by simp [dot];ring
  have k := mul_nonpos_of_nonneg_of_nonpos (mul_pos (h.pos hi) (h.pos hj)).le b
  rwa [← rule,h.scale hi,h.scale hj] at k

theorem compass_frame (h : StarOK O A) (oe : E ∈ A) (ca : A.card = 4) :
    ∃ T : V → V, Move T ∧ T (armDir O E) = (1,0) ∧
      (∃ a ∈ A.erase E, T (armDir O a) = (0,1)) ∧
      (∃ d ∈ A.erase E, T (armDir O d) = (0,-1)) := by
  have cnt : (A.erase E).card = 3 := by rw [card_erase_of_mem oe,ca]
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := card_eq_three.mp cnt
  have mi : i ∈ A.erase E := by rw [eq];simp
  have mj : j ∈ A.erase E := by rw [eq];simp
  have mk : k ∈ A.erase E := by rw [eq];simp
  obtain ⟨ei,ai⟩ := mem_erase.mp mi
  obtain ⟨ej,aj⟩ := mem_erase.mp mj
  obtain ⟨ek,ak⟩ := mem_erase.mp mk
  obtain ⟨T,m,e,r⟩ := four (h.compatible oe ai ei.symm) (h.compatible oe aj ej.symm)
    (h.compatible oe ak ek.symm) (h.compatible ai aj ij) (h.compatible ai ak ik)
    (h.compatible aj ak jk)
  have find (v : V) (mem : v ∈ ({(0,1),(-1,0),(0,-1)} : Set V)) :
      ∃ a ∈ A.erase E, T (armDir O a) = v := by
    rw [← r] at mem
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rcases mem with f|f|f
    · exact ⟨_,mi,f.symm⟩
    · exact ⟨_,mj,f.symm⟩
    exact ⟨_,mk,f.symm⟩
  exact ⟨T,m,e,find _ (by simp),find _ (by simp)⟩

theorem frame (h : StarOK O A) (oe : E ∈ A) (ca : A.card = 4) :
    ∃ T : V → V, Move T ∧ T (E.pt-O.pt) = (N (E.pt-O.pt),0) ∧
      (∃ a ∈ A.erase E, T (a.pt-O.pt) = (0,N (a.pt-O.pt))) ∧
      (∃ d ∈ A.erase E, T (d.pt-O.pt) = (0,-N (d.pt-O.pt))) := by
  obtain ⟨T,m,e,⟨a,ma,up⟩,⟨d,md,dn⟩⟩ := h.compass_frame oe ca
  have lift {j : Plane} (hj : j ∈ A) :
      T (j.pt-O.pt) = N (j.pt-O.pt) • T (armDir O j) := by
    rw [← m.scalar,h.scale hj]
  exact ⟨T,m,by rw [lift oe,e];ext <;>simp,
    ⟨a,ma,by rw [lift (mem_of_mem_erase ma),up];ext <;>simp⟩,
    ⟨d,md,by rw [lift (mem_of_mem_erase md),dn];ext <;>simp⟩⟩

theorem back_north (h : StarOK E B) (eo : O ∈ B) (cb : B.card = 4) (m : Move T)
    (east : T (E.pt-O.pt) = (N (E.pt-O.pt),0)) :
    ∃ b ∈ B.erase O, T (b.pt-E.pt) = (0,N (b.pt-E.pt)) := by
  obtain ⟨R,k,w,⟨a,ma,up⟩,⟨d,md,down⟩⟩ := h.compass_frame eo cb
  have flip : T (armDir E O) = (-1,0) := by
    have eq := m.neg (E.pt-O.pt)
    rw [neg_sub,east] at eq
    have p : 0 < N (E.pt-O.pt) := by rw [N_sub_comm];exact h.pos eo
    rw [armDir,m.scalar,eq,N_sub_comm]
    ext <;> simp [p.ne']
  have v {i : Plane} (mi : i ∈ B.erase O)
      (axis : (R (armDir E i)).1 = 0) : T (armDir E i) = (0,1) ∨ T (armDir E i) = (0,-1) := by
    have b := Select.moved_dot m (armDir E O) (armDir E i)
    rw [← Select.moved_dot k (armDir E O) (armDir E i),w,flip] at b
    exact vertical_of_unit ((m.norm _).trans (h.unit (mem_of_mem_erase mi))) (by simpa [dot,axis] using b)
  have choose {i : Plane} (mi : i ∈ B.erase O) (nz : T (armDir E i) = (0,1)) :
      T (i.pt-E.pt) = (0,N (i.pt-E.pt)) := by
    have t := congrArg T (h.scale (mem_of_mem_erase mi))
    rw [m.scalar,nz] at t
    rw [← t];ext <;> simp
  rcases v ma (by rw [up]) with a'|a'
  · exact ⟨_,ma,choose ma a'⟩
  rcases v md (by rw [down]) with d'|d'
  · exact ⟨_,md,choose md d'⟩
  have bad := Select.moved_dot m (armDir E a) (armDir E d)
  rw [← Select.moved_dot k (armDir E a) (armDir E d),a',d',up,down] at bad
  norm_num [dot] at bad

end StarOK
end Oct.Direct
