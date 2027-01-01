import OctDirectSelection

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Direct.Tie
open Oct.Lattice Oct.Marked Oct.Motion.PlaneLift Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
local notation "Net" => List (Plane × Plane)
variable {s t : Finset Plane} {K L : Net}

/-- Pure length minimum. No choice of tie breaker is used to obtain
graph-theoretic or angular restrictions at a junction. -/
structure Base (s : Finset Plane) (K : Net) : Prop where
  spans : Network s K
  primary : weight dist K = steiner dist s
  distinct : ∀ ⦃e⦄, e ∈ K → e.1 ≠ e.2

structure Reduced (s : Finset Plane) (K : Net) : Prop extends Base s K where
  fork : ∀ x ∈ nodes K, x ∉ s → 3 ≤ (neighbours K x).card

namespace Base
variable {x y : Plane} {e : Plane × Plane}

theorem least (h : Base s K) : Bridge.Rooted.Least dist s K :=
  ⟨travel,h.spans,h.primary.le⟩

theorem perm (h : Base s K) (p : K.Perm L) : Base s L := by
  exact ⟨h.spans.perm p,(weight_perm dist p).symm.trans h.primary,
    fun _ he => h.distinct (p.mem_iff.mpr he)⟩

theorem opens (h : Base s (e::K)) : ¬ Linked K e.1 e.2 :=
  h.least.indispensable (dist_pos.mpr (h.distinct List.mem_cons_self))

theorem noLoop (h : Base s K) (x : Plane) : x ∉ neighbours K x := by
  intro ne
  exact h.distinct ((mem_neighbours.mp ne).elim id id) rfl

theorem reverse_absent (h : Base s K) (he : (x,y) ∈ K) : (y,x) ∉ K := by
  intro k
  have pm := List.perm_cons_erase he
  apply (h.perm pm).opens
  rcases List.mem_cons.mp (pm.mem_iff.mp k) with e|m
  · exact (h.distinct he (congrArg Prod.snd e)).elim
  · exact (linked_edge m).symm

theorem nodup (h : Base s K) : K.Nodup := by
  apply List.nodup_iff_count_eq_one.mpr
  intro e he
  have pm := List.perm_cons_erase he
  have no : e ∉ K.erase e := fun m => (h.perm pm).opens (linked_edge m)
  rw [pm.count_eq e,List.count_cons_self,List.count_eq_zero_of_not_mem no]

theorem degree (h : Base s K) (x : Plane) :
    (neighbours K x).card = (through x K).length := by
  have nz : (through x K).Nodup := h.nodup.filter _
  rw [neighbours,card_image_of_injOn,List.toFinset_card_of_nodup nz]
  intro e he f hf eq
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := f
  obtain ⟨e,hx⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
  obtain ⟨f,hy⟩ := List.mem_filter.mp (List.mem_toFinset.mp hf)
  have n1 := h.distinct e
  have n2 := h.distinct f
  have out := h.reverse_absent e
  have i := of_decide_eq_true hx
  have j := of_decide_eq_true hy
  simp only [inc,other] at i j eq n1 n2
  split_ifs at eq <;> grind

theorem support (h : Base s K) (hu : x ∈ nodes K) : ∃ t ∈ s, Linked K x t := by
  obtain ⟨e,he,m⟩ := mem_nodes.mp hu
  obtain ⟨t,ht,k⟩ := h.least.support he (dist_pos.mpr (h.distinct he))
  refine ⟨t,ht,?_⟩
  rcases m with rfl|rfl
  · exact k
  · exact (linked_edge he).symm.trans k

theorem connected (h : Base s K) : Network (nodes K) K := by
  intro x hx y hy
  obtain ⟨a,ha,r⟩ := h.support hx
  obtain ⟨b,hb,t⟩ := h.support hy
  exact r.trans ((h.spans _ ha _ hb).trans t.symm)

theorem marks (h : Base s K) (many : 2 ≤ s.card) : s ⊆ nodes K :=
  fun _ hx => mem_nodes.mpr (h.spans.in_nodes many hx)

theorem size (h : Base s K) (many : 2 ≤ s.card) :
    K.length + 1 = (nodes K).card := by
  obtain ⟨L,n,_,u,R,eq⟩ := h.spans.span_with_remainder many
  have empty : R = [] := by
    cases R with
    | nil => rfl
    | cons e R =>
      apply False.elim
      have he : e ∈ K := eq.mem_iff.mpr (List.mem_append.mpr (.inr List.mem_cons_self))
      have low := h.primary.trans_le (steiner_le travel n)
      rw [weight_perm dist eq,weight_append,weight_cons] at low
      linarith [travel.nonneg R,dist_pos.mpr (h.distinct he)]
  subst R
  rw [List.append_nil] at eq
  have small := eq.length_eq
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
  have reach : Reaches {a} (nodes K) K :=
    fun P start r z hz => (h.connected _ (h.marks many ha) _ hz P r).mp
      (start _ (mem_singleton_self _))
  obtain ⟨B,_,sub,_,_,ct⟩ := reach.advance travel (.point a)
  rw [card_singleton] at ct
  have bound := card_le_card sub
  omega

theorem nonempty (h : Base s K) (many : 2 ≤ s.card) : 0 < K.length := by
  have z := card_le_card (h.marks many)
  have b := h.size many
  omega

end Base


end Oct.Direct.Tie
#print axioms Oct.Direct.Tie.Base.size
