import OctPassage
import MarkedEdgeLimit

/-! A signed limiting tree inside the chosen original disk. Its costs
and terminal placements are exact before excluding internal contractions. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Arbor
open Oct.Marked Oct.Motion Finset
open scoped Classical

open Oct.Extremal Filter Topology
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
    {T : Mesh V} {q : V → Vec} {a : Option M ↪ V}
    {hp : Positive T.faces (dev q)}
    {t : Skeleton M J} {n : ℕ} {p : Tree.Node M J → T.Pt}


open Oct.Lattice
open Oct.Bridge.Rooted (Strand Limit leaf)
variable {F : Vec → Vec}

theorem strand_move (h : Move F) {u v : T.Pt} {γ : ℝ → T.Pt}
    (g : Strand T q u v γ) : Strand T (F ∘ q) u v γ := by
  refine ⟨g.start,g.finish,g.cont,?_⟩
  intro b hb
  have eq (w : T.Pt) : T.coords (F ∘ q) w = F (T.coords q w) := develop_move h q w
  rw [eq,eq,eq,g.line b hb,mix,mix,h.add_eq,h.scalar,h.scalar]

theorem clear_move {s : Finset (Label T.faces)} (h : Move F) (u : Clear T.faces s q) :
    Clear T.faces s (F ∘ q) := by
  intro i l r d
  rw [cost_move h T.polygon,cost_move h T.polygon,cost_move h T.polygon]
  exact u d

namespace Passage
variable {x : ℕ → Tree.Node M J → T.Pt} (r : Passage T q hp a t x p)
include r

theorem strand [Finite V] (e : M ⊕ J) :
    ∃ γ, Strand T q (p (t.parent e)) (p (some e)) γ :=
  edge_limit hp (r.converges (t.parent e)) (r.converges (some e))
    (r.ok.mono fun _ h => h.edge e)

theorem weak [Finite V] [Nonempty J]
    (origin : q (a none)=0) (clean : Clear T.faces (anchors T a) q) :
    ∃ (R : Tree M J) (F : Vec → Vec) (s : ℝ) (len : M ⊕ J → ℝ), Move F ∧
      (∑ e, len e) = cost T.faces (anchors T a) q ∧
      Limit R T (F ∘ q) (markedHome T a) p 0 s len := by
  obtain ⟨R,F,s,ho,hF,h0,h1,hd⟩ := r.orient
  let len := N ∘ displacement T q t p
  have ct : (∑ e, len e) = cost T.faces (anchors T a) q := r.length_eq
  refine ⟨R,F,s,len,hF,ct,positive_move hF T.polygon hp,h0,h1,
    fun e => N_nonneg _,?_,?_,?_,?_,?_⟩
  · intro i
    rcases i with _|i
    · exact r.marks none
    · exact r.marks (some i)
  · intro i
    rw [zero_add]
    have root : p none = T.atLabel (a none) := r.marks none
    let z := fun i => T.coords (F ∘ q) (p i)
    have first : z none=0 := by
      unfold z
      rw [root,T.at_coords,Function.comp_apply,origin,hF.zero_eq]
    have diff (e : M ⊕ J) : z (some e) - z (t.parent e) = R.diff s len e := by
      have eq (i) : z i=F (T.coords q (p i)) := develop_move hF q _
      rw [eq,eq,←hF.sub]
      exact hd e
    exact Skeleton.integrate ho first diff i
  · intro e
    have eq : R.parent e=t.parent e := by simp [Tree.parent,Skeleton.parent,ho]
    rw [eq]
    obtain ⟨γ,g⟩ := r.strand e
    exact ⟨γ,strand_move hF g⟩
  · rw [home_eq,cost_move hF T.polygon,ct]
  · rw [home_eq]
    exact clear_move (T:=T) hF clean

end Passage
end Oct.Arbor
