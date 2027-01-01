import OctImageAtomic
import OctImageSubsets

/-! A six-site model inside a larger drawing must lie wholly on
one side of a marked joint. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace Oct.Images
open Oct.Marked Oct.Lattice Oct.Lattice.Assembly Oct.Direct Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s t l r : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
    {a b : Block} {v x y : Plane} {K L : Net} {C U W : Set Plane}

theorem part_model (b : Block) : StandardImage b.sites (part b) :=
  ⟨_,[b],.one b,(ink_one b).symm⟩

theorem side (cu : IsClosed U) (cw : IsClosed W) (joint : U ∩ W = {v})
    (sub : part b ⊆ U ∪ W) (legal : v ∈ part b → v ∈ b.sites) :
    part b ⊆ U ∨ part b ⊆ W := by
  have img := part_model b
  obtain ⟨cp,conn,marks,cost⟩ := img.optimal
  by_cases inb : v ∈ part b
  · have unite : (part b ∩ U) ∪ (part b ∩ W) = part b := by
      rw [←Set.inter_union_distrib_left,Set.inter_eq_self_of_subset_left sub]
    have meet : (part b ∩ U) ∩ (part b ∩ W) = {v} := by
      have t : (part b ∩ U) ∩ (part b ∩ W) = part b ∩ (U ∩ W) := by
        ext; simp only [Set.mem_inter_iff]; tauto
      rw [t,joint,Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr inb)]
    have c : IsPreconnected ((part b ∩ U) ∪ (part b ∩ W)) := by rw [unite];exact conn.isPreconnected
    have u := cp.isClosed.inter cu
    have w := cp.isClosed.inter cw
    have sites := indivisible b.exact_cost (by rw [b.card];omega) c u w meet
      (by rw [unite];exact cost) (by rw [unite];exact marks) (legal inb)
    rcases sites with l|r
    · have inc := img.required (piece_conn c u w meet).isPreconnected l Set.inter_subset_left
      exact .inl (fun z h => (show z ∈ part b ∩ U by rw [inc];exact h).2)
    · have a := piece_conn (U:=part b ∩ W) (W:=part b ∩ U)
        (by rw [Set.union_comm];exact c) w u ((Set.inter_comm _ _).trans meet)
      have inc := img.required a.isPreconnected r Set.inter_subset_left
      exact .inr (fun z h => (show z ∈ part b ∩ W by rw [inc];exact h).2)
  by_contra! bad
  obtain ⟨x,hx,xu⟩ := Set.not_subset.mp bad.1
  obtain ⟨y,hy,yw⟩ := Set.not_subset.mp bad.2
  obtain ⟨z,m,hz⟩ := isPreconnected_closed_iff.mp conn.isPreconnected U W cu cw sub
    ⟨y,hy,(sub hy).resolve_right yw⟩ ⟨x,hx,(sub hx).resolve_left xu⟩
  rw [joint,Set.mem_singleton_iff] at hz
  exact inb (hz ▸ m)

theorem locate (g : Layout t B Q) (sub : part b ⊆ ink Q)
    (legal : ∀ v ∈ t, v ∈ part b → v ∈ b.sites) :
    ∃ a ∈ Q, part b ⊆ part a := by
  induction g with
  | one a =>
    rw [ink_one] at sub
    exact ⟨a,by simp,sub⟩
  | @join s l r v A B P Q d h k test a z =>
    rw [ink_append] at sub
    have meet := glue (.join d h k test) h k d.both.1 d.both.2
    rcases side (compact h).1.isClosed (compact k).1.isClosed meet sub
      (legal _ (d.lc d.both.1)) with x|x
    · obtain ⟨b,hb,inc⟩ := a x (fun _ hx => legal _ (d.lc hx))
      exact ⟨_,List.mem_append_left _ hb,inc⟩
    · obtain ⟨b,hb,inc⟩ := z x (fun _ hx => legal _ (d.rc hx))
      exact ⟨_,List.mem_append_right _ hb,inc⟩

end Oct.Images

#print axioms Oct.Images.side
#print axioms Oct.Images.locate
