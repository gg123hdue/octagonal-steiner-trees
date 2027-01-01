import BridgeCutCount
import BridgeFixedRods
/-! Quantitative separation of the entire distal subtree. The lower bound uses only the current intrinsic prices. -/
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

theorem Track.reaches_node {X : Type} {K : List (X × X)} {f : Node M J → X}
    (b : Track T τ x u)
    (paid : ∀ e ∈ u.edges, Linked K (f (T.parent e)) (f (some e))) (a : y ∈ u.slots) :
    Linked K (f u.root) (f y) := by
  induction b with
  | @tip e i _ _ =>
    have eq : y = leaf i := List.mem_singleton.mp a
    subst y
    exact Linked.self _ _
  | @fork e j l r _ _ _ left right ih ig =>
    simp only [Limb.edges,List.mem_cons,List.mem_append] at paid
    rcases List.mem_cons.mp a with rfl|a
    · exact Linked.self _ _
    rcases List.mem_append.mp a with hm|hm
    · exact (left.link.rev.connects (paid _ (.inl rfl))).trans
        (ih (fun e h => paid e (.inr (.inr (.inl h)))) hm)
    · exact (right.link.rev.connects (paid _ (.inr (.inl rfl)))).trans
        (ig (fun e h => paid e (.inr (.inr (.inr h)))) hm)
open Finset

def standOff (A : Motion.Mesh V) (p : V → XY) (a : Option M ↪ V)
    (m : Option M) (u : Limb M J) (l : M ⊕ J → ℝ) :=
  cutPrice A p a (insert m u.owners) - u.inside l

variable [Fintype M] [Fintype J]

theorem Frozen.detour (h : Frozen T A a p t l g) (b : Track T τ x u)
    (d : e ∈ u.edges) (z : A.Pt) (m : Option M) :
    standOff A p a m u l ≤ A.oct p z (g (leaf m)) +
      (A.oct p (g (T.parent e)) z + A.oct p z (g (some e)) -
       A.oct p (g (T.parent e)) (g (some e))) := by
  let L := u.edges.map (Arbor.edge T g)
  let X := g (T.parent e)
  let Y := g (some e)
  let R := L.erase (X,Y)
  have perm : L.Perm ((X,Y)::R) := List.perm_cons_erase (List.mem_map.mpr ⟨e,d,rfl⟩)
  let H := (X,z)::(z,Y)::R
  have xz : Linked H X z := linked_edge List.mem_cons_self
  have zy : Linked H z Y := linked_edge (List.mem_cons_of_mem _ List.mem_cons_self)
  have retain {q r : A.Pt} (k : Linked L q r) : Linked H q r := by
    intro P hp
    apply k P
    intro f hf
    rcases List.mem_cons.mp (perm.mem_iff.mp hf) with rfl|hr
    · exact xz.trans zy P hp
    exact hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  have rootX : Linked H (g u.root) X := by
    apply retain
    exact b.reaches_node (fun i hi => linked_edge (List.mem_map.mpr ⟨i,hi,rfl⟩))
      (b.covers d (.inr rfl))
  let Z := (z,g (leaf m))::H
  have budget : cutPrice A p a (insert m u.owners) ≤ weight (A.oct p) Z := by
    apply h.linked_upper (x:=z)
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact linked_edge List.mem_cons_self
    apply Linked.mono _ (show ∀ f ∈ H, f ∈ Z from fun _ r => List.mem_cons_of_mem _ r)
    exact (rootX.trans xz).symm.trans (retain (b.wire_reaches g hi))
  have amount : weight (A.oct p) L = u.inside l := h.wire_bill u
  rw [weight_perm _ perm,weight_cons] at amount
  unfold Z H at budget
  rw [weight_cons,weight_cons,weight_cons] at budget
  change cutPrice A p a (insert m u.owners) - u.inside l ≤ A.oct p z (g (leaf m)) +
    (A.oct p X z + A.oct p z Y - A.oct p X Y)
  dsimp only at budget amount
  linarith only [budget,amount]

theorem Frozen.stand_off (h : Frozen T A a p t l g) (b : Track T τ x u)
    (d : e ∈ u.edges) {z : A.Pt} (on_rod : Rods.segment T A p g e z) (m : Option M) :
    standOff A p a m u l ≤ A.oct p z (g (leaf m)) := by
  apply (h.detour b d z m).trans
  exact add_le_of_nonpos_right (sub_nonpos.mpr on_rod)

theorem Frozen.stand_exact (h : Frozen T A a p t l g)
    (level : 1 ≤ alpha * plain A.faces (anchors A a) p)
    (b : Glued T τ u w) (outside : m ∈ w.owners) (touch : touches A p g m w.root) :
    standOff A p a m u l = l u.key := by
  rw [standOff,(h.cut_share level b outside touch).1,Limb.toll,add_sub_cancel_right]

end Oct.Bridge.Rooted
