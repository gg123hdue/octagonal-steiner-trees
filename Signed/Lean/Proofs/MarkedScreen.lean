import MarkedFanWall
import MarkedSight

/-! A separating line for each point of the part removed by a fan
deletion. Its estimate is required only on the opposite chain. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Oct.Lattice Finset Filter
open scoped Topology

variable {V : Type} [DecidableEq V] {T : Mesh V} {p : V → XY}
    {q a b z : V} {x : T.Pt} {n : XY} {c d : ℝ}

def Screen (T : Mesh V) (p : V → XY) (q : V) (n : XY) (c : ℝ) : Prop :=
  ∀ i ∈ vertices (spokes T.faces q), i ≠ q → dot n (p i) ≤ c

def Beyond (T : Mesh V) (p : V → XY) (q : V) (n : XY) (c : ℝ) (x : T.Pt) : Prop :=
  0 < x.val q ∧ c < dot n (T.coords p x)

theorem in_spokes (e : 0 < x.val q) : x.val ∈ realization (spokes T.faces q) := by
  obtain ⟨f,hf,w⟩ := x.property
  exact ⟨f,mem_filter.mpr ⟨hf,by by_contra k;exact e.ne' (w.2.1 _ k)⟩,w⟩

theorem Screen.level (h : Screen T p q n c) (u : x.val ∈ realization (spokes T.faces q))
    (out : x.val q=0) : dot n (T.coords p x) ≤ c := by
  obtain ⟨f,hf,k⟩ := u
  have eq : dot n (T.coords p x) = ∑ i ∈ f, x.val i * dot n (p i) := by
    have z : T.coords p x = ∑ i ∈ f, x.val i • p i :=
      (sum_subset (in_vertices (mem_filter.mp hf).1) (f:=fun i => x.val i • p i)
        (fun i _ o => by rw [k.2.1 _ o,zero_smul])).symm
    rw [z]
    change Pressure.dot _ _ = _
    have rev (a b : XY) : Pressure.dot a b = Pressure.dot b a := by
      simp [Pressure.dot,mul_comm]
    rw [rev,Pressure.dot_sum]
    apply sum_congr rfl
    intro i _
    rw [Pressure.dot_smul,rev]
    rfl
  rw [eq]
  calc
    _ ≤ ∑ i ∈ f, x.val i * c := by
      apply sum_le_sum
      intro i hi
      by_cases e : i=q
      · rw [e,out,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (h i (in_vertices hf hi) e) (k.1 i)
    _ = c := by rw [←sum_mul,k.2.2,one_mul]

theorem fan_screen
    (fan : Fan (Mesh.placement p) q (spokes T.faces q) a b z d)
    (s : Sector (vertices T.faces) (Mesh.placement p) q)
    (inward : 0 < x.val q) : ∃ n c, Screen T p q n c ∧ Beyond T p q n c x := by
  obtain ⟨f,hf,k⟩ := in_spokes inward
  obtain ⟨i,j,eq,pos,w,_⟩ := fan.supports s (vertex_mono (filter_subset _ _)) hf
  let n : XY := ((p i).2-(p j).2,(p j).1-(p i).1)
  have line (a : XY) :
      dot n a - dot n (p i) = area (p i) (p j) a := by
    simp [n,dot,area,det]
    ring
  refine ⟨n,dot n (p i),?_,inward,?_⟩
  · intro l hl ne
    apply sub_nonpos.mp
    rw [line]
    exact w _ hl ne
  have f0 : f ∈ T.faces := (mem_filter.mp hf).1
  obtain ⟨qi,qj,ij⟩ := turn_ne _ pos
  have t : T.Triangle ⟨f,f0⟩ i j q :=
    ⟨by change f = _;rw [eq];ext;simp [tri];grind,ij,qi.symm,qj.symm⟩
  apply sub_pos.mp
  rw [line,T.tri_area p t k,area_rot]
  exact mul_pos inward pos

end Oct.Marked
