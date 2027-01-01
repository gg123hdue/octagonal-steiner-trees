import MotionSector

/-! A face with a positive vertex and a nonlabel zero of the sweep.
If no such face existed, the property of having a positive vertex
would propagate to every face along the edge-connected dual graph. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked
namespace Oct.Motion

theorem propagate {V : Type} [DecidableEq V] {D : Complex V} (poly : Polygon D)
    (P : Finset V → Prop) (step : ∀ f ∈ D, ∀ g ∈ D,
      ∀ e : Finset V, e.card = 2 → e ⊆ f → e ⊆ g → P f → P g) :
    ∀ f ∈ D, ∀ g ∈ D, P f → P g := by
  induction poly with
  | start a =>
    intro f hf g hg
    rw [Finset.mem_singleton.mp hf,Finset.mem_singleton.mp hg]
    exact id
  | @ear D a e j poly ha he sub _ _ ih =>
    have old := ih (fun f hf g hg => step f (Finset.mem_insert_of_mem hf)
      g (Finset.mem_insert_of_mem hg))
    have up := step a (Finset.mem_insert_of_mem ha) _ (Finset.mem_insert_self _ _)
      e he sub (Finset.subset_insert _ _)
    have down := step _ (Finset.mem_insert_self _ _) a (Finset.mem_insert_of_mem ha)
      e he (Finset.subset_insert _ _) sub
    intro f hf g hg
    rcases Finset.mem_insert.mp hf with h|h <;> rcases Finset.mem_insert.mp hg with k|k
    · rw [h,k]; exact id
    · rw [h]; exact fun u => old _ ha _ k (down u)
    · rw [k]; exact fun u => up (old _ h _ ha u)
    · exact old _ h _ k

namespace Mesh
variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V}
  {n : ℕ} {p : V → XY} {hp : Positive T.faces (placement p)}
  {a b c i j : V} {o : T.Cycle}

theorem edge_zero {f : Face T.faces} (hi : i ∈ f.val) (hj : j ∈ f.val) (ne : i ≠ j)
    (w : V → ℝ) (opposite : (0 < w i ∧ w j < 0) ∨ (w i = 0 ∧ w j = 0)) :
    ∃ x ∈ panel T.faces f, T.sweep w x = 0 ∧ ∀ k, x ≠ T.atLabel k := by
  obtain ⟨t,ht,hu,h⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1-t)*w i + t*w j = 0 := by
    rcases opposite with ⟨u,v⟩|⟨u,v⟩
    · have d : 0 < w i - w j := by linarith
      refine ⟨w i / (w i-w j),div_pos u d,(div_lt_one d).mpr (by linarith),?_⟩
      field_simp
      ring
    · exact ⟨1/2,by norm_num,by norm_num,by simp [u,v]⟩
  obtain ⟨x,hx,eq,_⟩ := T.blend (fun _ => 0) ht.le hu.le
    (show T.atLabel i ∈ panel T.faces f from dirac_mem hi)
    (show T.atLabel j ∈ panel T.faces f from dirac_mem hj)
  refine ⟨x,hx,?_,?_⟩
  · rw [T.sweep_mix _ eq,T.sweep_label,T.sweep_label,h]
  · intro k e
    rw [e] at eq
    have u : k = i := by
      by_contra bad
      have g := congrFun eq i
      simp [atLabel,asPoint,dirac,mix,ne,Ne.symm bad] at g
      linarith
    have v := congrFun eq j
    simp [atLabel,asPoint,dirac,mix,u,ne.symm] at v
    linarith

namespace Cycle.Wall
variable (w : o.Wall n p hp a b)

theorem seed (ex : T.ExactSides o) (inside : o.inner a b c) :
    ∃ (f : Face T.faces) (x : T.Pt) (k : V), x ∈ panel T.faces f ∧ w.zero x ∧
      (∀ i, x ≠ T.atLabel i) ∧ k ∈ f.val ∧ 0 < w.w k := by
  by_contra bad
  let P := fun f : Finset V => ∃ k ∈ f, 0 < w.w k
  have nonneg (f : Finset V) (hf : f ∈ T.faces) (u : P f) (j : V) (hj : j ∈ f) : 0 ≤ w.w j := by
    by_contra! neg
    obtain ⟨i,hi,pos⟩ := u
    have ne : i ≠ j := by rintro rfl; linarith
    obtain ⟨x,hx,e,out⟩ := edge_zero (T:=T) (f:=⟨f,hf⟩) hi hj ne w.w (Or.inl ⟨pos,neg⟩)
    exact bad ⟨_,x,i,hx,e,out,hi,pos⟩
  have step (f : Finset V) (hf : f ∈ T.faces) (g : Finset V) (_ : g ∈ T.faces)
      (e : Finset V) (he : e.card = 2) (sub : e ⊆ f) (sg : e ⊆ g) (u : P f) : P g := by
    by_contra hn
    obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp he
    have vanish (k : V) (hk : k ∈ ({i,j}:Finset V)) : w.w k = 0 :=
      le_antisymm (le_of_not_gt (fun r => hn ⟨k,sg hk,r⟩)) (nonneg f hf u _ (sub hk))
    obtain ⟨x,hx,eq,out⟩ := edge_zero (T:=T) (f:=⟨f,hf⟩) (sub (by simp)) (sub (by simp))
      ne w.w (Or.inr ⟨vanish _ (by simp),vanish _ (by simp)⟩)
    obtain ⟨k,hk,pos⟩ := u
    exact bad ⟨_,x,k,hx,eq,out,hk,pos⟩
  obtain ⟨f,hf,fc⟩ := mem_vertices.mp (T.full c)
  have allP (g : Finset V) (hg : g ∈ T.faces) : P g :=
    propagate T.polygon P step _ hf _ hg ⟨c,fc,w.pos c inside⟩
  have no_out (i : V) : ¬o.outer a b i := by
    intro h
    obtain ⟨g,hg,gi⟩ := mem_vertices.mp (T.full i)
    exact (w.neg i h).not_ge (nonneg g hg (allP g hg) _ gi)
  have top : Function.Surjective o.code := o.code.surjective
  have many : 0 < Fintype.card V := (Nat.zero_le _).trans_lt (o.bound c)
  obtain ⟨i,hi⟩ := top ⟨0,many⟩
  obtain ⟨j,hj⟩ := top ⟨Fintype.card V-1,by omega⟩
  have l : o.r i = 0 := congrArg Fin.val hi
  have r : o.r j = Fintype.card V-1 := congrArg Fin.val hj
  have u := no_out i
  have v := no_out j
  have := o.bound b
  have link : Number.Near (Fintype.card V) (o.r a) (o.r b) := by
    unfold outer at u v
    unfold Number.Near
    omega
  obtain ⟨g,hg,ga,gb,_⟩ := (ex a b w.distinct).mpr link
  obtain ⟨x,hx,eq,out⟩ := edge_zero (T:=T) (f:=⟨g,hg⟩) ga gb w.distinct w.w
    (Or.inr ⟨w.left,w.right⟩)
  obtain ⟨k,hk,pos⟩ := allP g hg
  exact bad ⟨_,x,k,hx,eq,out,hk,pos⟩

end Cycle.Wall
end Mesh
end Oct.Motion
