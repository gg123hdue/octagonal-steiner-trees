import OctDirectSelection
import OctDirectSplit
import OctDirectRods

/-! Marked splits assemble trivalent classifications without losing edge multiplicity. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s l r : Finset Plane} {K L R : Net} {x : Plane}

def Standard (s : Finset Plane) (K : Net) : Prop :=
  ∃ A P, Layout s A P ∧ ∀ d : Plane → Plane → ℝ,
    (∀ x y, d x y = d y x) → weight d K = weight d (P.flatMap Block.rods)

def FullRule := ∀ {s : Finset Plane} {K : Net},
  2 ≤ s.card → Exact s → Pruned s K → Full s K → FullPlacement s K → Standard s K

theorem Standard.single {b : Block} (sites : b.sites = s)
    (bill : ∀ d : Plane → Plane → ℝ, (∀ x y, d x y = d y x) → weight d K = weight d b.rods) :
    Standard s K := by
  subst s
  exact ⟨_,_,.one b,fun d sym => by simpa using bill d sym⟩

theorem Standard.join (a : Standard l L) (b : Standard r R)
    (part : Divide s l r x) (test : Assembly.Compatible l r x) (pm : K.Perm (L++R)) : Standard s K := by
  obtain ⟨A,P,h,p⟩ := a
  obtain ⟨B,Q,g,q⟩ := b
  refine ⟨_,_,Layout.join part h g ?_,?_⟩
  · intro i hi j hj
    rw [← h.tracks _ hi _ part.both.1,← g.tracks _ part.both.2 _ hj]
    exact test _ hi _ hj
  intro d sym
  rw [weight_perm d pm,weight_append,p d sym,q d sym,List.flatMap_append,weight_append]

theorem Standard.equal (h : Standard s K) : weight chord K = weight dist K := by
  obtain ⟨A,P,g,p⟩ := h
  rw [p chord chord_travel.sym,p dist dist_comm,layout_chord g]

theorem pruned_standard (rule : FullRule) {s : Finset Plane} {K : Net} (many : 2 ≤ s.card) (attain : Exact s)
    (h : Pruned s K) : Standard s K := by
  by_cases meet : ∃ x ∈ s, 2 ≤ (neighbours K x).card
  · obtain ⟨x,mx,deg⟩ := meet
    obtain ⟨l,r,L,R,pm,u,j,a,b,la,lb,g,k⟩ := pruned_split h many mx deg
    have cut : Divide s l r x := ⟨u,j,a,b⟩
    have low : steiner dist l + steiner dist r ≤ steiner dist s := by
      rw [← g.toLive.primary,← k.toLive.primary,← weight_append,← weight_perm dist pm,h.toLive.primary]
    obtain ⟨valid,left,right⟩ := cut.necessary attain low
    exact (pruned_standard rule a left g).join (pruned_standard rule b right k) cut valid pm
  push Not at meet
  suffices leaves : Full s K from rule many attain h leaves (equality_selection many attain h leaves)
  intro x hx
  have lt := meet x hx
  have n := h.toLive.marks many hx
  obtain ⟨⟨a,b⟩,he,eq⟩ := mem_nodes.mp n
  have pos : (neighbours K x).Nonempty := by
    rcases eq with rfl|rfl
    · exact ⟨b,mem_neighbours.mpr (.inl he)⟩
    exact ⟨a,mem_neighbours.mpr (.inr he)⟩
  have := card_pos.mpr pos
  omega
termination_by s.card

theorem standard_primary (rule : FullRule) (many : 2 ≤ s.card) (attain : Exact s)
    (net : Network s K) (price : weight dist K = steiner dist s) :
    Chosen dist chord s K ∧ weight chord K = weight dist K ∧
    ∀ x y, (x,y) ∈ K → x ≠ y → ∃ i < 8, y.pt-x.pt = dist x y • compass i :=
  all_primary many (fun _ h => (pruned_standard rule many attain h).equal) net price

theorem reduced_standard (rule : FullRule) (many : 2 ≤ s.card) (attain : Exact s)
    (net : Network s K) (price : weight dist K = steiner dist s)
    (distinct : ∀ ⦃e⦄, e ∈ K → e.1 ≠ e.2)
    (fork : ∀ x ∈ nodes K, x ∉ s → 3 ≤ (neighbours K x).card) : Standard s K :=
  pruned_standard rule many attain (all_pruned many
    (fun _ h => (pruned_standard rule many attain h).equal) net price distinct fork)

end Oct.Direct

#print axioms Oct.Direct.pruned_standard
#print axioms Oct.Direct.standard_primary
#print axioms Oct.Direct.reduced_standard
