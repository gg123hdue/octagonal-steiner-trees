import OctSample
import OctTint

/-! Freeze only the combinatorial type. Junctions can merge and edges
can lose length in this limit. The total cost remains an equality. -/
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


structure Passage (T : Mesh V) (q : V → Vec) (hp : Positive T.faces (dev q))
    (a : Option M ↪ V) (t : Skeleton M J) (x : ℕ → Tree.Node M J → T.Pt)
    (p : Tree.Node M J → T.Pt) : Prop where
  ok : ∀ᶠ n in commonLimit, Sample T q hp a n t (x n)
  converges : ∀ i, Tendsto (fun n => x n i) commonLimit (𝓝 (p i))

namespace Passage

theorem extract (hp : Positive T.faces (dev q)) (a : Option M ↪ V)
    (many : 2 ≤ Fintype.card M) (c : Fintype.card J=Fintype.card M-1)
    (clean : Clear T.faces (anchors T a) q) :
    ∃ (t : Skeleton M J) (x : ℕ → Tree.Node M J → T.Pt) (p : Tree.Node M J → T.Pt),
      Passage T q hp a t x p := by
  have card : 3 ≤ (endsAt a).card := by
    rw [endsAt,card_image_of_injective _ a.injective,card_univ,Fintype.card_option]
    omega
  have h := (select_eventually hp card clean).filter_mono along_le
  obtain ⟨t,ht⟩ := select_finite (h.mono fun n hn => by
    obtain ⟨_,hn⟩ := hn
    exact Sample.exists_one hp c hn)
  letI : Nonempty T.Pt := ⟨T.atLabel (a none)⟩
  obtain ⟨x,hx⟩ := Select.along_witness ht
  obtain ⟨p,_,h⟩ := select_compact (a:=x) isCompact_univ
    (Eventually.of_forall fun _ => Set.mem_univ _)
  exact ⟨t,x,p,hx,tendsto_pi_nhds.mp h⟩

variable {x : ℕ → Tree.Node M J → T.Pt}
    (r : Passage T q hp a t x p)
include r
theorem marks (i : Option M) : p (tip i) = T.atLabel (a i) :=
  tendsto_nhds_unique (r.converges (tip i)) (tendsto_const_nhds.congr'
    (r.ok.mono fun _ h => (h.marks i).symm))

theorem coord (i : Tree.Node M J) :
    Tendsto (fun n => T.coords q (x n i)) commonLimit (𝓝 (T.coords q (p i))) :=
  ((T.coords_cont q).tendsto _).comp (r.converges i)

theorem edge (e : M ⊕ J) :
    Tendsto (fun n => displacement T q t (x n) e) commonLimit (𝓝 (displacement T q t p e)) :=
  (r.coord (some e)).sub (r.coord (t.parent e))

theorem length_eq :
    (∑ e, Lattice.N (displacement T q t p e)) = cost T.faces (anchors T a) q := by
  have u : Tendsto (fun n => ∑ e, Smooth.G n (displacement T q t (x n) e))
      commonLimit (𝓝 (∑ e, Lattice.N (displacement T q t p e))) :=
    tendsto_finsetSum _ (fun e _ => Select.smooth_limit along_id (r.edge e))
  exact tendsto_nhds_unique u (((sm_cost_limit T.polygon (anchors T a) q).mono_left along_le).congr'
    (r.ok.mono fun _ h => h.cost_eq.symm))

theorem orient [Nonempty J] :
    ∃ (R : Tree M J) (F : Vec → Vec) (s : ℝ), R.outgoing=t.out ∧ Lattice.Move F ∧
      0 ≤ s ∧ s ≤ 1 ∧ ∀ e, F (displacement T q t p e) =
        R.diff s (Lattice.N ∘ displacement T q t p) e :=
  Skeleton.limiting t r.edge (r.ok.mono fun _ h => h.stars)

end Passage
end Oct.Arbor
