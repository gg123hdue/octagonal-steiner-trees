import OctDirectAnglePair

/-! Four separated unit rays form the compass cross. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Lattice
local notation "V" => (ℝ × ℝ)
variable {x y z w v : V} {p : ℝ}

private theorem axis (n : N y = 1) (l : y.1 ≤ 0) (s : y.2 = 0) : y = (-1,0) := by
  have k : -y.1 = 1 := by simpa [N,s,abs_of_nonpos l,neg_nonneg.mpr l] using n
  exact Prod.ext (by change y.1 = -1;linarith) s

private theorem split_pair (ly : y.1 ≤ 0) (lz : z.1 ≤ 0) (h : Compatible y z)
    (k : 0 ≤ y.2*z.2) : (y.1 = 0 ∧ z.2 = 0) ∨ (z.1 = 0 ∧ y.2 = 0) := by
  have b := h.dot_le
  unfold dot at b
  have a := mul_nonneg_of_nonpos_of_nonpos ly lz
  have n {x : V} (hx : N x = 1) (e : x.1 = 0) : x.2 ≠ 0 := by
    intro r
    rw [show x = 0 from Prod.ext e r,N_zero] at hx
    norm_num at hx
  have d := mul_eq_zero.mp (show y.2*z.2 = 0 by linarith)
  rcases mul_eq_zero.mp (show y.1*z.1 = 0 by linarith) with g|g
  · exact .inl ⟨g,d.resolve_left (n h.unit g)⟩
  exact .inr ⟨g,d.resolve_right (n h.symm.unit g)⟩

private theorem shut (l : w.1 ≤ 0) (y0 : y.1 = 0) (z0 : z.2 = 0)
    (lz : z.1 ≤ 0) (yz : Compatible y z) (yw : Compatible y w) (zw : Compatible z w) :
    ({y,z,w} : Set V) = {(0,1),(-1,0),(0,-1)} := by
  have west := axis yz.symm.unit lz z0
  subst z
  have e := zw.dot_le
  simp [dot] at e
  have vert := vertical_of_unit yw.symm.unit (le_antisymm l e)
  have s := yw.dot_le
  rcases vertical_of_unit yw.unit y0 with rfl|rfl <;> rcases vert with rfl|rfl
  · norm_num [dot] at s
  · rfl
  · ext; simp [or_comm,or_left_comm]
  norm_num [dot] at s

private theorem three (ly : y.1 ≤ 0) (lz : z.1 ≤ 0) (lw : w.1 ≤ 0)
    (yz : Compatible y z) (yw : Compatible y w) (zw : Compatible z w)
    (k : 0 ≤ y.2*z.2) : ({y,z,w} : Set V) = {(0,1),(-1,0),(0,-1)} := by
  rcases split_pair ly lz yz k with ⟨a,b⟩|⟨a,b⟩
  · exact shut lw a b lz yz yw zw
  rw [Set.insert_comm]
  exact shut lw a b ly yz.symm zw yw

private theorem same_sign (a b c : ℝ) :
    0 ≤ a*b ∨ 0 ≤ a*c ∨ 0 ≤ b*c := by
  rcases le_total 0 a with p|p <;> rcases le_total 0 b with q|q <;>
    rcases le_total 0 c with r|r <;>
    first | exact .inl (mul_nonneg p q) | exact .inl (mul_nonneg_of_nonpos_of_nonpos p q)
          | exact .inr (.inl (mul_nonneg p r)) | exact .inr (.inl (mul_nonneg_of_nonpos_of_nonpos p r))
          | exact .inr (.inr (mul_nonneg q r)) | exact .inr (.inr (mul_nonneg_of_nonpos_of_nonpos q r))

private theorem frame (hp : 0 ≤ p ∧ p ≤ r/4) (xy : Compatible (A p) y)
    (xz : Compatible (A p) z) (xw : Compatible (A p) w)
    (yz : Compatible y z) (yw : Compatible y w) (zw : Compatible z w) :
    A p = (1,0) ∧ ({y,z,w} : Set V) = {(0,1),(-1,0),(0,-1)} := by
  have l := chart_left hp xy
  have m := chart_left hp xz
  have n := chart_left hp xw
  have full : ({y,z,w} : Set V) = {(0,1),(-1,0),(0,-1)} := by
    rcases same_sign y.2 z.2 w.2 with k|k|k
    · exact three l m n yz yw zw k
    · rw [show ({y,z,w} : Set V) = {y,w,z} by ext;simp [or_comm]]
      exact three l n m yw yz zw.symm k
    rw [show ({y,z,w} : Set V) = {z,w,y} by ext;simp [or_comm,or_left_comm]]
    exact three m n l zw yz.symm yw.symm k
  have north : (0,1) ∈ ({y,z,w} : Set V) := by rw [full];simp
  have h : Compatible (A p) (0,1) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at north
    rcases north with k|k|k
    · rwa [k]
    · rwa [k]
    rwa [k]
  have b := h.dot_le
  simp [dot,A] at b
  exact ⟨by simp [A,le_antisymm b hp.1],full⟩

theorem four (xy : Compatible x y) (xz : Compatible x z) (xw : Compatible x w)
    (yz : Compatible y z) (yw : Compatible y w) (zw : Compatible z w) :
    ∃ T : V → V, Move T ∧ T x = (1,0) ∧
      ({T y,T z,T w} : Set V) = {(0,1),(-1,0),(0,-1)} := by
  obtain ⟨p,T,hp,m,e⟩ := normalize_vector xy.unit
  have a := xy.map m
  have b := xz.map m
  have c := xw.map m
  rw [e] at a b c
  obtain ⟨east,rest⟩ := frame hp a b c (yz.map m) (yw.map m) (zw.map m)
  exact ⟨T,m,e.trans east,rest⟩

theorem no_five (xy : Compatible x y) (xz : Compatible x z) (xw : Compatible x w)
    (yz : Compatible y z) (yw : Compatible y w) (zw : Compatible z w)
    (xv : Compatible x v) (yv : Compatible y v) (zv : Compatible z v) (wv : Compatible w v) : False := by
  obtain ⟨T,m,e,rest⟩ := four xy xz xw yz yw zw
  have safe (u : V) (hu : u ∈ ({(0,1),(-1,0),(0,-1)} : Set V)) : dot u (T v) ≤ 0 := by
    rw [← rest] at hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl
    · exact (yv.map m).dot_le
    · exact (zv.map m).dot_le
    exact (wv.map m).dot_le
  have a := (xv.map m).dot_le
  rw [e] at a
  have b := safe (0,1) (by simp)
  have c := safe (-1,0) (by simp)
  have d := safe (0,-1) (by simp)
  simp [dot] at a b c d
  have k : T v = 0 := Prod.ext (le_antisymm a c) (le_antisymm b d)
  have bad := (xv.map m).symm.unit
  rw [k,N_zero] at bad
  norm_num at bad

section Indexed
variable {ι : Type*} {rays : ι → V} {S : Finset ι}

/-- No injectivity assumption on the indexed rays is needed. -/
theorem degree_le_four (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Compatible (rays i) (rays j)) :
    S.card ≤ 4 := by
  classical
  by_contra! many
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have m : 3 < (S.erase v).card := by rw [Finset.card_erase_of_mem hv];omega
  obtain ⟨a,b,c,d,ma,mb,mc,md,ab,ac,ad,bc,bd,cd⟩ := Finset.three_lt_card_iff.mp m
  simp only [Finset.mem_erase] at ma mb mc md
  exact no_five (h _ ma.2 _ mb.2 ab) (h _ ma.2 _ mc.2 ac) (h _ ma.2 _ md.2 ad)
    (h _ mb.2 _ mc.2 bc) (h _ mb.2 _ md.2 bd) (h _ mc.2 _ md.2 cd)
    (h _ ma.2 _ hv ma.1) (h _ mb.2 _ hv mb.1) (h _ mc.2 _ hv mc.1) (h _ md.2 _ hv md.1)

theorem degree_four (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Compatible (rays i) (rays j))
    (size : S.card = 4) :
    ∃ T : V → V, Move T ∧ (fun i => T (rays i)) '' (S : Set ι) =
      {(1,0),(0,1),(-1,0),(0,-1)} := by
  classical
  obtain ⟨a,b,c,d,ma,mb,mc,md,ab,ac,ad,bc,bd,cd⟩ :=
    Finset.three_lt_card_iff.mp (show 3 < S.card by omega)
  obtain ⟨T,m,e,k⟩ := four (h _ ma _ mb ab) (h _ ma _ mc ac) (h _ ma _ md ad)
    (h _ mb _ mc bc) (h _ mb _ md bd) (h _ mc _ md cd)
  have eq : S = {a,b,c,d} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset ma (Finset.insert_subset mb (Finset.insert_subset mc (Finset.singleton_subset_iff.mpr md)))
    rw [size]
    exact (show 4 ≤ ({a,b,c,d} : Finset ι).card by simp [ab,ac,ad,bc,bd,cd])
  refine ⟨T,m,?_⟩
  rw [eq]
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,e,k]

end Indexed
end Oct.Direct

#print axioms Oct.Direct.dot_nonpos
#print axioms Oct.Direct.right_angle
#print axioms Oct.Direct.four
#print axioms Oct.Direct.no_five
#print axioms Oct.Direct.degree_four
#print axioms Oct.Direct.degree_le_four
