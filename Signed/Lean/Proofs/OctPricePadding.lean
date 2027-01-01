import OctContinuum

/-! Bounds under adding sites near one fixed terminal. The map
back to the old set moves at most one endpoint of a noncollapsed
edge. This gives a one-radius estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Oct.Density
open Marked MST Oct.Lattice Motion.PlaneLift Finset MeasureTheory
open scoped Classical ENNReal

variable {s t : Finset Plane} {C : Set Plane} {x y : Plane} {δ : ℝ}

theorem close (h : s ⊆ t) (i : x ∈ s) (pos : 0 < δ)
    (near : ∀ z ∈ t, z ∉ s → dist x z < δ) :
    terminalPrice s ≤ terminalPrice t + t.card * δ := by
  let f : ↥t → ↥s := fun z => if hz : z.val ∈ s then ⟨z,hz⟩ else ⟨x,i⟩
  have fixed (z : ↥t) (hz : z.val ∈ s) : (f z).val = z.val := by simp [f,hz]
  have free (z : ↥t) (hz : z.val ∉ s) : (f z).val = x := by simp [f,hz]
  have onto : univ.image f = univ := by
    apply eq_univ_of_forall
    intro z
    exact mem_image.mpr ⟨⟨z.val,h z.property⟩,mem_univ _,Subtype.ext (fixed _ z.property)⟩
  let d := planeDist (Subtype.val : ↥t → Plane)
  let e := planeDist (Subtype.val : ↥s → Plane)
  have u (a b : ↥t) : e (f a) (f b) ≤ 1 * d a b + δ := by
    rw [one_mul]
    change dist (f a).val (f b).val ≤ dist a.val b.val + δ
    by_cases ha : a.val ∈ s
    · rw [fixed a ha]
      by_cases hb : b.val ∈ s
      · rw [fixed b hb];exact le_add_of_nonneg_right pos.le
      rw [free b hb]
      exact (dist_triangle_right _ _ _).trans (add_le_add le_rfl (near b b.property hb).le)
    rw [free a ha]
    by_cases hb : b.val ∈ s
    · rw [fixed b hb,add_comm]
      exact (dist_triangle _ _ _).trans (add_le_add (near a a.property ha).le le_rfl)
    rw [free b hb,dist_self]
    exact add_nonneg dist_nonneg pos.le
  have g := price_map_bound (d:=d) (e:=e) (fun _ _ => dist_comm _ _)
    (fun _ _ => dist_comm _ _) f zero_le_one pos.le u univ
  rw [onto,one_mul,card_univ,Fintype.card_coe] at g
  exact g

theorem same (h : s ⊆ t) (k : ↑t ⊆ C) (m : IsConnected C)
    (opt : μH[1] C = ENNReal.ofReal (steiner dist s)) : steiner dist t = steiner dist s := by
  have u := Haus.lower m k
  rw [opt,ENNReal.ofReal_le_ofReal_iff (steiner_nn s)] at u
  obtain ⟨w,r,tree,_⟩ := plane_attains t
  exact le_antisymm u (steiner_tree_le _ ⟨w,h.trans r,tree⟩)

end Oct.Density
