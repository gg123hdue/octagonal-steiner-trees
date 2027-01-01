import MarkedLongest

/-!
If two triangles on the same edge have their third vertices on the same
strict side, their developments overlap away from the edge. Give explicit
nonnegative barycentric coordinates of a common developed point, with
positive mass at each of the two distinct third vertices.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset

theorem shared_masses {x y z w : Plane}
    (a : 0 < turn x y z) (b : 0 < turn x y w) :
    ∃ i j k r s t : ℝ, 0 ≤ i ∧ 0 ≤ j ∧ 0 < k ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 < t ∧
      i+j+k=1 ∧ r+s+t=1 ∧
      i • x.pt + j • y.pt + k • z.pt = r • x.pt + s • y.pt + t • w.pt := by
  let α := turn w y z
  let β := turn x w z
  let γ := turn x y w
  let δ := turn x y z
  have total : α + β + γ = δ := by
    simp only [α,β,γ,δ,turn,Lattice.det,Prod.fst_sub,Prod.snd_sub]
    ring
  have center : α • x.pt + β • y.pt + γ • z.pt = δ • w.pt := by
    apply Prod.ext <;> simp [α,β,γ,δ,turn,Lattice.det] <;> ring
  let A := max α 0
  let B := max β 0
  let S := A+B+γ
  have hA : 0 ≤ A := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  have hS : 0 < S := add_pos_of_nonneg_of_pos (add_nonneg hA hB) b
  have hα : 0 ≤ A-α := sub_nonneg.mpr (le_max_left _ _)
  have hβ : 0 ≤ B-β := sub_nonneg.mpr (le_max_left _ _)
  refine ⟨A/S,B/S,γ/S,(A-α)/S,(B-β)/S,δ/S,
    div_nonneg hA hS.le,div_nonneg hB hS.le,div_pos b hS,div_nonneg hα hS.le,
    div_nonneg hβ hS.le,div_pos a hS,?_,?_,?_⟩
  · rw [← add_div,← add_div]
    exact div_self hS.ne'
  · rw [← add_div,← add_div,show A-α+(B-β)+δ = S by unfold S; linarith,div_self hS.ne']
  · have factor (c : ℝ) (u : ℝ × ℝ) : (c/S) • u = S⁻¹ • c • u := by
      rw [div_eq_mul_inv,mul_comm,mul_smul]
    rw [factor,factor,factor,factor,factor,factor,← smul_add,← smul_add,← smul_add,← smul_add,
      ← center,sub_smul,sub_smul]
    congr 1
    abel

variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane} {i j u v : V}

def mass3 (i j k : V) (a b c : ℝ) (w : V) :=
  if w=i then a else if w=j then b else if w=k then c else 0

theorem mass_point (g : Polygon D) (p : V → Plane) (h : tri i j u ∈ D)
    {a b c : ℝ} (A : 0 ≤ a) (B : 0 ≤ b) (C : 0 < c) (sum : a+b+c=1) :
    ∃ x : Point D, x.val ∈ simplex (tri i j u) ∧ x.val u=c ∧
      (develop D p x).pt = a • (p i).pt + b • (p j).pt + c • (p u).pt := by
  obtain ⟨ij,iu,ju⟩ := three_distinct (i:=i) (j:=j) (k:=u) (g.card _ h) rfl
  let w := mass3 i j u a b c
  have wi : w i = a := by simp [w,mass3]
  have wj : w j = b := by simp [w,mass3,Ne.symm ij]
  have wu : w u = c := by simp [w,mass3,Ne.symm iu,Ne.symm ju]
  have hw : w ∈ simplex (tri i j u) := by
    refine ⟨?_,?_,?_⟩
    · intro z
      unfold w mass3
      split_ifs
      · exact A
      · exact B
      · exact C.le
      · exact le_rfl
    · intro z hz
      simp only [tri,mem_insert,mem_singleton,not_or] at hz
      simp [w,mass3,hz.1,hz.2.1,hz.2.2]
    · simpa [tri,ij,iu,ju,wi,wj,wu,add_assoc] using sum
  refine ⟨⟨_,_,h,hw⟩,hw,wu,?_⟩
  change (evaluate p (vertices D) w).pt = _
  rw [← evaluate_subset p (in_vertices h) hw]
  simp [tri,evaluate,ij,iu,ju,wi,wj,wu,add_assoc]

theorem Positive.no_overlap (pos : Positive D p) (g : Polygon D)
    (h : tri i j u ∈ D) (k : tri i j v ∈ D) (hu : 0 < turn (p i) (p j) (p u))
    (hv : 0 < turn (p i) (p j) (p v)) : tri i j u = tri i j v := by
  obtain ⟨a,b,c,r,s,t,A,B,C,R,S,T,xs,ys,eq⟩ := shared_masses hu hv
  obtain ⟨x,hx,xc,ex⟩ := mass_point g p h A B C xs
  obtain ⟨y,hy,_,ey⟩ := mass_point g p k R S T ys
  obtain ⟨ij,iu,ju⟩ := three_distinct (i:=i) (j:=j) (k:=u) (g.card _ h) rfl
  have adj : Adjacent (tri i j u) (tri i j v) :=
    Or.inr ⟨{i,j},by simp [ij],by rw [← tri_ends];exact subset_insert _ _,
      by rw [← tri_ends];exact subset_insert _ _⟩
  have same := pos ⟨_,h⟩ ⟨_,k⟩ adj x hx y hy (Plane.ext (ex.trans (eq.trans ey.symm)))
  subst y
  by_cases uv : u=v
  · rw [uv]
  have z := hy.2.1 u (by simp [tri,Ne.symm iu,Ne.symm ju,uv])
  exact (C.ne' (xc.symm.trans z)).elim

end Oct.Marked
