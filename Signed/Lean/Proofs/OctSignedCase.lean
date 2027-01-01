import OctRecenter

/-! Fixed coloured trees on weak octagonal disks. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Finset Oct.Lattice.Assembly
open scoped Classical

variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

/-- Classification of an irreducible signed representative with
its *original* covering of marks. The colors are not prescribed. -/
def SignedCase (n : ℕ) : Prop :=
  ∀ {M J V : Type} [DecidableEq V] [Fintype V] [DecidableEq M] [DecidableEq J]
    [Fintype M] [Fintype J] {T : Mesh V} {a : Option M ↪ V} {p : V → XY}
    {A : Tree M J} {s : ℝ} {l : M ⊕ J → ℝ} {Y : Node M J → T.Pt},
    2 ≤ Fintype.card M → Fintype.card M + 1 = n →
    Limit A T p (markedHome T a) Y 0 s l →
    0 < ∑ e, l e → (∑ e, l e) ≤ Oct.alpha * plain T.faces (anchors T a) p →
    Single ((anchors T a).image (fun i => dev p i.val))

variable [Fintype M] [DecidableEq M] [Fintype V] {n : ℕ}

theorem signed_to_mesh (r : SignedCase n) (many : 2 ≤ Fintype.card M)
    (size : Fintype.card M + 1 = n) (pos : Positive T.faces (dev p))
    (clear : Clear T.faces (anchors T a) p)
    (high : cost T.faces (anchors T a) p ≤ Oct.alpha * plain T.faces (anchors T a) p) :
    Single ((anchors T a).image (fun i => dev p i.val)) := by
  let o := p (a none)
  let x := centered p o
  have origin : x (a none) = 0 := sub_self _
  have hp := centered_valid T.polygon pos o
  have c (S) : cost T.faces S x = cost T.faces S p :=
    ((rebase p o).cost_eq zero_lt_one T.polygon S).trans (one_mul _)
  have clean : Clear T.faces (anchors T a) x := by
    intro i l u k
    rw [c,c,c]
    exact clear k
  let J₀ := Fin (Fintype.card M - 1)
  have jc : Fintype.card J₀ = Fintype.card M - 1 := Fintype.card_fin _
  have jn : Nonempty J₀ := ⟨⟨0,by omega⟩⟩
  obtain ⟨t,z,y,g⟩ := Passage.extract hp a many jc clean
  obtain ⟨A,F,s,l,hf,eq,h⟩ := g.weak origin clean
  have bill := (centered_price T.polygon p o (anchors T a))
  have scaled : plain T.faces (anchors T a) (F ∘ x) = plain T.faces (anchors T a) p :=
    (rotated_bill hf T.polygon x _).trans bill
  rw [c] at eq
  have strict : 0 < cost T.faces (anchors T a) p := by
    have big : 2 ≤ (anchors T a).card := by
      rw [←home_eq,card_image_of_injective _ (markedHome T a).injective,card_univ,Fintype.card_option]
      omega
    exact (mul_pos alpha_pos (marked_pos T pos _ big)).trans_le
      (Oct.marked_disk T.polygon (pos.valid T.polygon) _)
  apply restore_original (o:=o) hf
  exact r many size h (strict.trans_eq eq.symm) (by rw [eq,scaled];exact high)

end Oct.FixedType
