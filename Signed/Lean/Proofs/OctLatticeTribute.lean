import OctLatticeRigidBlock

/-! Group all endpoint loads by terminal. A displaced common end is
charged once, via the zero leaf at the shared terminal. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Oct.Lattice.Assembly
noncomputable section
open Marked Finset Motion.PlaneLift Sector Model
open scoped Classical
namespace Joint

variable {s : Finset Plane} {P : List Block} {a : Block} {z : Plane}

/-- The load is zero off the block. -/
def tipLoad (a : Block) (z : Plane) : V :=
  if m : z ∈ a.sites then (a.inward_at m).choose else 0

theorem tipLoad_at (a : Block) (hz : z ∈ a.sites) : a.Inward z (tipLoad a z) := by
  rw [tipLoad,dite_eq_left hz]
  exact (a.inward_at hz).choose_spec

theorem sources : tips.map Rod.src = Six.marks := rfl

theorem source_injective : ∀ e ∈ tips, ∀ w ∈ tips, e.src = w.src → e = w := by
  have h : (tips.map Rod.src).Nodup := sources.symm ▸ (distinct Six.far)
  exact (List.nodup_map_iff_inj_on (h.of_map Rod.src)).mp h

theorem tip_member {e : Rod} (he : e ∈ tips) : e.src ∈ Six.terminals := by
  change e.src ∈ Six.marks.toFinset
  rw [List.mem_toFinset,← sources]
  exact List.mem_map_of_mem he

theorem tipLoad_eq (a : Block) {e : Rod} (he : e ∈ tips) :
    tipLoad a (a.place e.src) = a.orient e.load := by
  obtain ⟨w,hw,hx,f⟩ := tipLoad_at a (z:=a.place e.src) (mem_image_of_mem _ (tip_member he))
  have eq := source_injective w hw e he (a.inj hx)
  rw [← f, eq]

/-- The block contribution, as the sum of work over all sites. -/
theorem boundary_sum (h : Incidence s P) (ha : a ∈ P)
    (p d : Plane → V) (rel : ∀ x ∈ Six.terminals, p x = d (a.place x)) :
    boundary a p = -∑ z ∈ s, dot (tipLoad a z) (d z) := by
  rw [boundary]
  congr 1
  rw [← Finset.sum_subset (h.cover.member ha) (by
    intro x _ hx
    simp [tipLoad,hx,dot])]
  rw [Block.sites,Finset.sum_image a.inj.injOn,Six.terminals,
    List.sum_toFinset _ (distinct Six.far),← sources,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply,tipLoad_eq a he,rel _ (tip_member he)]

def members (P : List Block) (z : Plane) :=
  P.toFinset.filter (fun b => z ∈ b.sites)

theorem is_member {a : Block} :
    a ∈ members P z ↔ a ∈ P ∧ z ∈ a.sites := by
  simp [members]

theorem work_bound (h : Incidence s P) (d : V)
    (pinned : (members P z).card ≠ 2 → d = 0) :
    ∑ a ∈ P.toFinset, dot (tipLoad a z) d ≤ u * N d := by
  by_cases e : (members P z).card = 2
  · obtain ⟨a,b,ne,m⟩ := Finset.card_eq_two.mp e
    have sa : a ∈ P ∧ z ∈ a.sites := is_member.mp (by rw [m]; simp)
    have sb : b ∈ P ∧ z ∈ b.sites := is_member.mp (by rw [m]; simp)
    have k := h.joint_support sa.1 sb.1 ne sa.2 sb.2 (tipLoad_at a sa.2)
      (tipLoad_at b sb.2) d
    have red : ∑ c ∈ members P z, dot (tipLoad c z) d =
        ∑ c ∈ P.toFinset, dot (tipLoad c z) d := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro c hc hm
      have g : z ∉ c.sites := fun hz => hm (is_member.mpr ⟨List.mem_toFinset.mp hc,hz⟩)
      simp [tipLoad,g,dot]
    rw [← red,m,Finset.sum_pair ne]
    have add (f g : V) : dot (f+g) d = dot f d + dot g d := by simp [dot]; ring
    rwa [add] at k
  · rw [pinned e]
    simp [dot]

end Joint
end
end Oct.Lattice.Assembly
