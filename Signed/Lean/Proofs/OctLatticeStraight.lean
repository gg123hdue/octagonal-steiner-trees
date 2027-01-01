import OctLatticeFreeTips

/-!
A terminal-clear growth order obtained from the unmodified planar minimum.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

variable {s : Finset Plane} {K L : List (Plane × Plane)} {P : List Plane}

def Clean (s : Finset Plane) (L : List (Plane × Plane)) : Prop :=
  ∀ e ∈ L, ∀ t ∈ Set.Ico (0:ℝ) 1, ∀ z : ↥s, line e.1 e.2 t ≠ z.val

theorem fill {K L : List (Plane × Plane)} {P : List Plane} (h : FreeTips s L) (tree : PlaneTree P K) (clear : Clean s K)
    (reach : Reaches P.toFinset s L)
    (done : ∀ z ∈ P, z ∈ s → ∀ f ∈ L, ¬ inc z f) :
    ∃ Q G, Straight (Subtype.val : ↥s → Plane) Q G ∧
      weight dist G ≤ weight dist K + weight dist L := by
  by_cases enough : s ⊆ P.toFinset
  · refine ⟨P,K,⟨tree,Subtype.val_injective,?_,clear⟩,le_add_of_nonneg_right (travel.nonneg L)⟩
    exact fun z => List.mem_toFinset.mp (enough z.property)
  have cross : ∃ e ∈ L, ¬ (e.1 ∈ P.toFinset ↔ e.2 ∈ P.toFinset) := by
    by_contra! stuck
    exact enough (fun _ hz => reach (· ∈ P.toFinset) (fun _ hp => hp) stuck _ hz)
  obtain ⟨e,he,crossed⟩ := cross
  obtain ⟨x,y,hx,direction⟩ : ∃ x y : Plane, x ∈ P ∧ (e=(x,y) ∨ e=(y,x)) := by
    by_cases a : e.1 ∈ P.toFinset
    · exact ⟨_,_,List.mem_toFinset.mp a,.inl rfl⟩
    have b : e.2 ∈ P.toFinset := by_contra fun t => crossed (iff_of_false a t)
    exact ⟨_,_,List.mem_toFinset.mp b,.inr rfl⟩
  have hit : inc x e ∧ inc y e := by rcases direction with rfl|rfl <;> simp [inc]
  have out : x ∉ s := fun hs => done _ hx hs e he hit.1
  have edge : (x,y) ∈ L ∨ (y,x) ∈ L := by
    rcases direction with rfl|rfl
    · exact .inl he
    exact .inr he
  have clean : Clean s ((x,y)::K) := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl|g
    · exact h.clear edge out
    exact clear _ g
  have fresh : ∀ z ∈ y::P, z ∈ s → ∀ f ∈ L.erase e, ¬ inc z f := by
    intro z hz marked f hf
    rcases List.mem_cons.mp hz with rfl|u
    · exact h.isolate he marked hit.2 _ hf
    exact done _ u marked _ (List.mem_of_mem_erase hf)
  have perm := List.perm_cons_erase he
  have short : (L.erase e).length < L.length := by
    rw [perm.length_eq,List.length_cons]
    omega
  have reached : Reaches (y::P).toFinset s (L.erase e) := by
    intro D hp hm
    rw [List.toFinset_cons] at hp
    apply reach D (fun _ hu => hp _ (mem_insert_of_mem hu))
    intro f hf
    rcases List.mem_cons.mp (perm.mem_iff.mp hf) with rfl|g
    · have both : D x ∧ D y :=
        ⟨hp x (mem_insert_of_mem (List.mem_toFinset.mpr hx)),hp y (mem_insert_self _ _)⟩
      rcases direction with rfl|rfl
      · exact iff_of_true both.1 both.2
      exact iff_of_true both.2 both.1
    exact hm _ g
  obtain ⟨Q,G,straight,cost⟩ := fill (L:=L.erase e) (h.sub List.erase_sublist) (tree.grow hx y)
    clean reached fresh
  refine ⟨Q,G,straight,cost.trans_eq ?_⟩
  rw [weight_perm dist perm,weight_cons,weight_cons]
  have price : dist e.1 e.2 = dist x y := by
    rcases direction with rfl|rfl
    · rfl
    exact dist_comm _ _
  rw [price]
  ring
termination_by L.length

theorem Uncut.straight (uncut : Uncut s) (many : 3 ≤ s.card) :
    ∃ P K, Straight (Subtype.val : ↥s → Plane) P K ∧ weight dist K ≤ steiner dist s := by
  obtain ⟨L,h⟩ := optimum s
  have tips := free uncut h
  obtain ⟨z,hz,r⟩ := tips.root h.network many
  have lift : Reaches [z].toFinset s L := by simpa using r
  obtain ⟨P,K,ready,bound⟩ := fill tips (.root z) (by simp [Clean]) lift
    (fun i hi inside => (hz ((List.mem_singleton.mp hi) ▸ inside)).elim)
  rw [weight_nil,zero_add,h.cost] at bound
  exact ⟨P,K,ready,bound⟩

end Assembly

end
end Oct.Lattice
