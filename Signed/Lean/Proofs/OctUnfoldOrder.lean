import OctDirectSelection
import MarkedLift

/-! Re-root the unlabelled planar tree at a fork for the sole purpose of
unfolding. The list of uncovered edges counts down to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Oct.Unfold
open Oct.Lattice Oct.Marked Oct.Direct Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K L R : Net} {P : List Plane} {x y : Plane}

def Span (s : Finset Plane) (K : Net) := ∃ P L, PlaneTree P L ∧ P.Nodup ∧
  (∀ x ∈ nodes K, x ∈ P) ∧
  (∀ e ∈ L, e.1 ∉ s ∧ e.2 ∈ neighbours K e.1) ∧
  (∀ e ∈ K, e.2 ∈ neighbours L e.1)

structure Bud (s : Finset Plane) (K : Net) (P : List Plane) (L R : Net) : Prop where
  tree : PlaneTree P L
  dup : P.Nodup
  slots : R.length + P.length = (nodes K).card
  seed : ∃ x ∈ nodes K, x ∈ P
  seen : ∀ x ∈ P, x ∈ s → ∃ y ∈ P, y ∈ neighbours K x
  use : ∀ e ∈ L, e.1 ∉ s ∧ e.2 ∈ neighbours K e.1
  todo : ∀ e ∈ K, e ∈ R ∨ e.2 ∈ neighbours L e.1

theorem reverse {x y : Plane} (h : y ∈ neighbours K x) : x ∈ neighbours K y :=
  mem_neighbours.mpr (mem_neighbours.mp h).symm

theorem Bud.go (b : Bud s K P L R) (leaves : Full s K)
    (hx : x ∈ P) (hy : y ∉ P) (e : Plane × Plane) (he : e ∈ K)
    (eq : e = (x,y) ∨ e = (y,x)) :
    e ∈ R ∧ Bud s K (y::P) ((x,y)::L) (R.erase e) := by
  have n : y ∈ neighbours K x := mem_neighbours.mpr (by rcases eq with rfl|rfl; exact .inl he; exact .inr he)
  have out : x ∉ s := by
    intro m
    obtain ⟨z,hz,q⟩ := b.seen x hx m
    obtain ⟨w,hw⟩ := card_eq_one.mp (leaves x m)
    rw [hw,mem_singleton] at n q
    exact hy ((q.trans n.symm) ▸ hz)
  have rem : e ∈ R := by
    rcases b.todo e he with h|h
    · exact h
    exfalso
    apply hy
    rcases eq with rfl|rfl <;> rcases mem_neighbours.mp h with h|h
    · exact (b.tree.endpoints _ h).2
    · exact (b.tree.endpoints _ h).1
    · exact (b.tree.endpoints _ h).1
    · exact (b.tree.endpoints _ h).2
  refine ⟨rem,.grow b.tree hx y,List.nodup_cons.mpr ⟨hy,b.dup⟩,?_,?_,?_,?_,?_⟩
  · have c := (List.perm_cons_erase rem).length_eq
    have d := b.slots
    simp only [List.length_cons] at c ⊢
    omega
  · obtain ⟨z,hz,hm⟩ := b.seed
    exact ⟨z,hz,List.mem_cons_of_mem _ hm⟩
  · intro z hz m
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨x,List.mem_cons_of_mem _ hx,reverse n⟩
    obtain ⟨v,hv,q⟩ := b.seen z hz m
    exact ⟨v,List.mem_cons_of_mem _ hv,q⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨out,n⟩
    exact b.use _ ha
  · intro f hf
    rcases b.todo f hf with h|h
    · rcases List.mem_cons.mp ((List.perm_cons_erase rem).mem_iff.mp h) with rfl|h
      · right
        rcases eq with rfl|rfl
        · exact mem_neighbours.mpr (.inl List.mem_cons_self)
        · exact mem_neighbours.mpr (.inr List.mem_cons_self)
      exact .inl h
    exact .inr (mem_neighbours.mpr ((mem_neighbours.mp h).imp
      (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)))

theorem Bud.finish {R L : Net} {P : List Plane} (b : Bud s K P L R) (h : Live s K) (leaves : Full s K) :
    Span s K := by
  by_cases good : ∀ e ∈ K, e.1 ∈ P ↔ e.2 ∈ P
  · obtain ⟨a,ha,hm⟩ := b.seed
    have all : ∀ x ∈ nodes K, x ∈ P :=
      fun x hx => (h.connected _ ha _ hx (· ∈ P) good).mp hm
    have sub : nodes K ⊆ P.toFinset := fun x hx => List.mem_toFinset.mpr (all x hx)
    have le := card_le_card sub
    rw [List.toFinset_card_of_nodup b.dup] at le
    have slots := b.slots
    have nil : R = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨P,L,b.tree,b.dup,all,b.use,fun e he => (b.todo e he).resolve_left ?_⟩
    simp [nil]
  push Not at good
  obtain ⟨⟨x,y⟩,he,q⟩ := good
  rcases q with ⟨hx,hy⟩|⟨hx,hy⟩
  · obtain ⟨rem,step⟩ := b.go leaves hx hy _ he (.inl rfl)
    exact step.finish h leaves
  · obtain ⟨rem,step⟩ := b.go leaves hy hx _ he (.inr rfl)
    exact step.finish h leaves
termination_by R.length
decreasing_by
  all_goals
    have c := (List.perm_cons_erase rem).length_eq
    rw [List.length_cons] at c
    omega

theorem orient (h : Live s K) (leaves : Full s K) (many : 2 ≤ s.card)
    (hx : x ∈ nodes K) (unmarked : x ∉ s) : Span s K := by
  have init : Bud s K [x] [] K := by
    exact ⟨.root x,by simp,h.size many,⟨x,hx,by simp⟩,
      by simp [unmarked],by simp,fun _ he => .inl he⟩
  exact init.finish h leaves

end Oct.Unfold

#print axioms Oct.Unfold.orient
