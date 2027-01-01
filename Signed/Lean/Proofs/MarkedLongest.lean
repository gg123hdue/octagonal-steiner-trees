import MarkedQuad
/-!
The longest side of a nontrivial flat triangle. Every side may be compared
in the original octagonal norm. For the descent argument we count each
side in both directions.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset

theorem on_line {x y z : Plane} (ne : x≠y) (flat : turn x y z = 0) :
    ∃ t : ℝ, z = line x y t := by
  simp only [turn,Lattice.det,Prod.fst_sub,Prod.snd_sub] at flat
  by_cases hx : y.pt.1 = x.pt.1
  · have hy : y.pt.2 - x.pt.2 ≠ 0 := sub_ne_zero.mpr (fun eq =>
      ne (Plane.ext (Prod.ext hx.symm eq.symm)))
    have hz : z.pt.1 = x.pt.1 := by
      rw [hx,sub_self,zero_mul,zero_sub,neg_eq_zero] at flat
      exact sub_eq_zero.mp ((mul_eq_zero.mp flat).resolve_left hy)
    refine ⟨(z.pt.2-x.pt.2)/(y.pt.2-x.pt.2),?_⟩
    apply Plane.ext
    apply Prod.ext
    · simp [line,hx,hz]
    · simp [line,div_mul_cancel₀ _ hy]
  · have he := sub_ne_zero.mpr hx
    refine ⟨(z.pt.1-x.pt.1)/(y.pt.1-x.pt.1),?_⟩
    apply Plane.ext
    apply Prod.ext
    · simp [line,div_mul_cancel₀ _ he]
    · simp [line]
      field_simp
      linarith

theorem within_longest {x y z : Plane} (ne : x≠y) (xz : x≠z) (yz : y≠z)
    (flat : turn x y z = 0) (a : dist x z ≤ dist x y) (b : dist y z ≤ dist x y) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, z = line x y t := by
  obtain ⟨t,rfl⟩ := on_line ne flat
  have h₀ := line_dist x y 0 t
  have h₁ := line_dist x y 1 t
  rw [line_zero,zero_sub,abs_neg] at h₀
  rw [line_one] at h₁
  have pos := dist_pos.mpr ne
  have lower : |1-t| ≤ 1 := le_of_mul_le_mul_right
    ((h₁.symm.le.trans b).trans (one_mul _).symm.le) pos
  have upper : |t| ≤ 1 := le_of_mul_le_mul_right
    ((h₀.symm.le.trans a).trans (one_mul _).symm.le) pos
  refine ⟨t,⟨?_,?_⟩,rfl⟩
  · have lt : 1-t ≤ 1 := (le_abs_self _).trans lower
    exact lt_of_le_of_ne (by linarith) (by intro eq;rw [← eq,line_zero] at xz;exact xz rfl)
  · exact lt_of_le_of_ne ((le_abs_self _).trans upper)
      (by intro eq;rw [eq,line_one] at yz;exact yz rfl)

variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane} {a : Finset V}
  {i j k u v : V} {t : ℝ}

def NoZero (D : Complex V) (p : V → Plane) : Prop :=
  ∀ a ∈ D, ∀ i ∈ a, ∀ j ∈ a, i≠j → p i ≠ p j

def perimeter (p : V → Plane) (a : Finset V) : ℝ :=
  ∑ i ∈ a, ∑ j ∈ a, dist (p i) (p j)

theorem per_tri (p : V → Plane) (n : a.card=3) (eq : a=tri i j k) :
    perimeter p a = 2*(dist (p i) (p j) + dist (p i) (p k) + dist (p j) (p k)) := by
  obtain ⟨ij,ik,jk⟩ := three_distinct (i:=i) (j:=j) (k:=k) n eq
  simp [perimeter,eq,tri,ij,ik,jk]
  rw [dist_comm (p j) (p i),dist_comm (p k) (p j),dist_comm (p k) (p i)]
  ring

theorem per_line (n : a.card=3) (eq : a=tri i j k)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (e : p k = line (p i) (p j) t) :
    perimeter p a = 4 * dist (p i) (p j) := by
  have h := line_add (p i) (p j) ht.1.le ht.2
  rw [line_one] at h
  rw [per_tri p n eq,e,dist_comm (p j) (line _ _ t)]
  linarith

theorem longest (p : V → Plane) (n : a.card=3) :
    ∃ i j k, a=tri i j k ∧ dist (p i) (p k) ≤ dist (p i) (p j) ∧
      dist (p j) (p k) ≤ dist (p i) (p j) := by
  obtain ⟨i,j,k,_,_,_,eq⟩ := card_eq_three.mp n
  change a = tri i j k at eq
  by_cases h : dist (p i) (p k) ≤ dist (p i) (p j) ∧ dist (p j) (p k) ≤ dist (p i) (p j)
  · exact ⟨_,_,_,eq,h⟩
  rcases le_total (dist (p i) (p k)) (dist (p j) (p k)) with e|e
  · refine ⟨j,k,i,eq.trans (tri_shift _ _ _).symm,?_,?_⟩
    · rw [dist_comm]
      exact le_of_not_ge fun o => h ⟨e.trans o,o⟩
    · rw [dist_comm];exact e
  · have f : a=tri i k j := eq.trans (by ext;simp [tri];grind)
    refine ⟨_,_,_,f,?_,?_⟩
    · exact le_of_not_ge fun o => h ⟨o,e.trans o⟩
    · rw [dist_comm];exact e

theorem NoZero.between (nz : NoZero D p) (g : Polygon D)
    (ha : a ∈ D) (eq : a=tri i j k) (h : Flat p a)
    (b : dist (p i) (p k) ≤ dist (p i) (p j))
    (c : dist (p j) (p k) ≤ dist (p i) (p j)) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, p k = line (p i) (p j) t := by
  have flat := (flat_iff p (i:=i) (j:=j) (k:=k) (g.card _ ha) eq).mp h
  obtain ⟨ij,ik,jk⟩ := three_distinct (i:=i) (j:=j) (k:=k) (g.card _ ha) eq
  have hi : i ∈ a := by simp [eq,tri]
  have hj : j ∈ a := by simp [eq,tri]
  have hk : k ∈ a := by simp [eq,tri]
  exact within_longest (nz _ ha _ hi _ hj ij) (nz _ ha _ hi _ hk ik)
    (nz _ ha _ hj _ hk jk) flat b c

theorem Quad.shrinks (q : Quad D p i j u v t) (nz : NoZero D p)
    (flat : Flat p (tri i j u)) (small : perimeter p (tri i j u) ≤ perimeter p (tri i j v)) :
    dist (p v) (p u) < dist (p i) (p j) := by
  rw [per_line (q.disk.card _ q.second) rfl q.between q.on_side,
      per_tri p (q.disk.card _ q.first) rfl] at small
  obtain ⟨r,hr,eq⟩ := nz.between q.disk q.first rfl flat
    (by linarith [dist_nonneg (x:=p j) (y:=p u)]) (by linarith [dist_nonneg (x:=p i) (y:=p u)])
  have pos : 0 < dist (p i) (p j) :=
    dist_pos.mpr (nz _ q.first i (by simp [tri]) j (by simp [tri]) q.ne.1)
  rw [q.on_side,eq,line_dist]
  apply mul_lt_of_lt_one_left pos
  exact abs_lt.mpr ⟨by linarith [hr.2,q.between.1],by linarith [hr.1,q.between.2]⟩

end Oct.Marked
