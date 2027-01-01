import OctDirectBare
import OctDirectCompass

/-! Reduction of a lexicographic optimum and the Euclidean squeeze. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Marked Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K L : Net}

open Oct.Motion.PlaneLift

theorem pruned_choice (many : 2 ≤ s.card) : ∃ K, Pruned s K := by
  obtain ⟨W,w,_⟩ := choose_plane many
  let F (n : ℕ) := ∃ L, Chosen dist chord s L ∧ L.length = n
  have h : ∃ n, F n := ⟨_,W,w,rfl⟩
  obtain ⟨K,hk,len⟩ := Nat.find_spec h
  have few (Z : Net) (n : Network s Z) (c : Shortcut Z K) : K.length ≤ Z.length := by
    rw [len]
    exact Nat.find_min' h ⟨Z,hk.transfer travel chord_travel n c,rfl⟩
  have live : Live s K := by
    refine ⟨hk,?_⟩
    intro e he loop
    have pm := List.perm_cons_erase he
    have alt : Network s (K.erase e) := by
      intro x hx y hy P hp
      apply (hk.spans.perm pm) x hx y hy P
      intro f hf
      rcases List.mem_cons.mp hf with rfl | m
      · rw [loop]
      · exact hp _ m
    have lo := few _ alt (fun d g => by
      rw [weight_perm d pm,weight_cons,loop,g.refl,zero_add])
    have hi := pm.length_eq
    simp only [List.length_cons] at hi
    omega
  refine ⟨K,live,?_⟩
  intro x hx out
  rw [live.degree]
  by_contra! bad
  obtain ⟨L,n,c,b⟩ := hk.spans.shorten_all out hx (by omega)
  exact (not_le.mpr b) (few L n c)

/-- No isolation, finite enumeration, or classification of the other
minimizing topologies is needed for this implication. -/
theorem all_primary (many : 2 ≤ s.card)
    (standard : ∀ W, Pruned s W → weight chord W = weight dist W)
    (net : Network s K) (price : weight dist K = steiner dist s) :
    Chosen dist chord s K ∧ weight chord K = weight dist K ∧
    ∀ x y, (x,y) ∈ K → x ≠ y → ∃ i < 8, y.pt - x.pt = dist x y • compass i := by
  obtain ⟨W,h⟩ := pruned_choice many
  obtain ⟨c,eq⟩ := h.toLive.toChosen.all (standard W h) weight_chord_le net price
  exact ⟨c,eq,fun _ _ e ne => compass_of_weight eq e ne⟩

theorem all_pruned (many : 2 ≤ s.card)
    (standard : ∀ W, Pruned s W → weight chord W = weight dist W)
    (net : Network s K) (price : weight dist K = steiner dist s)
    (distinct : ∀ ⦃e⦄, e ∈ K → e.1 ≠ e.2)
    (fork : ∀ x ∈ nodes K, x ∉ s → 3 ≤ (neighbours K x).card) : Pruned s K :=
  ⟨⟨(all_primary many standard net price).1,distinct⟩,fork⟩

end Oct.Direct

#print axioms Oct.Direct.pruned_choice
#print axioms Oct.Direct.all_primary
