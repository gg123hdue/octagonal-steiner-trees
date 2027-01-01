import BridgeCutExact
/-! Splitting at a marked metric fibre yields two smaller signed equality components and an exact ambient bottleneck identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray XY)
open Oct.Marked Oct.Smooth
open Oct.Extremal (dev cost plain plain_ultra)
open Oct.Arbor (anchors)
open scoped Classical


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m n : Option M}
  {u v w : Limb M J}

variable {V : Type} [DecidableEq V] {A : Motion.Mesh V} {a : Option M ↪ V}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}

open Finset
variable [Fintype M] [Fintype J] {P Q : Part A M}

structure Component (T : Topology M J) (A : Motion.Mesh V) (a : Option M ↪ V)
    (p : V → XY) (t : ℝ) (l : M ⊕ J → ℝ) (g : Node M J → A.Pt)
    (m : Option M) (x : Node M J) (u : Limb M J) (P : Part A M) : Prop
    extends Front T A a p t l g x u P where
  base : touches A p g m x
  away : m ∉ u.owners
  initial : 0 < l u.key
  many : 5 ≤ Fintype.card P.I
  smaller : Fintype.card P.I < Fintype.card M
  level : cutPrice A p a (insert m P.names) = P.weight
  low : cost A.faces ((insert m P.names).image (A.idx ∘ a)) p = P.weight

structure SplitAt (T : Topology M J) (τ : Colour ≃ Colour) (A : Motion.Mesh V) (a : Option M ↪ V)
    (p : V → XY) (t : ℝ) (l : M ⊕ J → ℝ) (g : Node M J → A.Pt)
    (m : Option M) (e : M ⊕ J) (j : J) (u v w : Limb M J) (P Q : Part A M) : Prop
    extends Pivot T τ (touches A p g m) m e j u v w where
  first : Component T A a p t l g m (joint j) u P
  second : Component T A a p t l g m (joint j) v Q
  separate : ∀ i ∈ u.owners, ∀ k ∈ v.owners, i ≠ k
  across : ∀ i ∈ u.owners, ∀ k ∈ v.owners,
    between A p a i k = max (between A p a i m) (between A p a m k)

omit [Fintype M] [Fintype J] in
theorem Limb.one_owner (u : Limb M J) : ∃ m, m ∈ u.owners := by
  induction u with
  | tip e i => exact ⟨i,by simp [Limb.marks]⟩
  | fork e j x y left _ =>
    obtain ⟨m,hm⟩ := left
    exact ⟨m,by rw [fork_owners];exact mem_union_left _ hm⟩

theorem Frozen.component (h : Frozen T A a p t l g)
    (level : 1 ≤ alpha * plain A.faces (anchors A a) p)
    (b : Glued T τ u w) (outside : m ∈ w.owners)
    (missed : ∃ i, i ≠ m ∧ i ∉ u.owners)
    (touch : touches A p g m w.root) (out : ¬ touches A p g m u.root) :
    ∃ P, Component T A a p t l g m w.root u P := by
  have pos := h.cut_head b.left touch out
  obtain ⟨P,f⟩ := h.clip level b (fun _ => h.cannot_share b.left pos)
  have away : m ∉ u.owners := fun here => b.exclusive (Limb.in_owners.mp outside)
    (Limb.in_owners.mp here)
  have eq := h.cut_exact level b outside touch f
  exact ⟨P,f,touch,away,pos,h.cut_large level b outside touch f pos,
    f.cut_smaller away missed,eq.1,eq.2⟩

theorem Frozen.split_at (h : Frozen T A a p t l g)
    (level : 1 ≤ alpha * plain A.faces (anchors A a) p) (distinct : separated A p g)
    (τ : Colour ≃ Colour) (hit : touches A p g m (joint j)) :
    ∃ e q u v w P Q, SplitAt T τ A a p t l g m e q u v w P Q := by
  obtain ⟨e,q,u,v,w,k⟩ := distinct.pivot T τ hit
  have whole := k.glued
  have outside := whole.exclusive k.outside
  have l : m ∈ (Limb.fork u.key q v w).owners :=
    Limb.in_owners.mpr (List.mem_append_right _ k.outside)
  have r : m ∈ (Limb.fork v.key q w u).owners :=
    Limb.in_owners.mpr (List.mem_append_left _ k.outside)
  have distincts : ∀ i ∈ u.owners, ∀ b ∈ v.owners, i ≠ b := by
    rintro i hi b hb rfl
    exact whole.shift_left.exclusive (List.mem_append_left _ (Limb.in_owners.mp hb))
      (Limb.in_owners.mp hi)
  obtain ⟨i,hi⟩ := u.one_owner
  obtain ⟨b,hb⟩ := v.one_owner
  have ni : i ≠ m := by
    rintro rfl
    exact outside (List.mem_append_left _ (Limb.in_owners.mp hi))
  have nb : b ≠ m := by
    rintro rfl
    exact outside (List.mem_append_right _ (Limb.in_owners.mp hb))
  obtain ⟨P,left⟩ := h.component level whole.shift_left l
    ⟨b,nb,fun z => distincts b z b hb rfl⟩ k.centre k.left
  obtain ⟨Q,right⟩ := h.component level whole.shift_right r
    ⟨i,ni,fun z => distincts i hi i z rfl⟩ k.centre k.right
  refine ⟨e,q,u,v,w,P,Q,k,left,right,distincts,?_⟩
  intro s hs d hd
  exact (h.cut_share level whole.shift_left l k.centre).2.2 s hs d
    (Limb.in_owners.mpr (List.mem_append_left _ (Limb.in_owners.mp hd)))


end Oct.Bridge.Rooted
