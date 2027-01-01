import OctLatticeGermTransport

/-! A positive disk has a finite, fully supported mesh on its actual
vertices. The reindexing gives a transfer on all barycentric points. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Lattice.Germ
open Finset Oct.Marked
open Oct.Motion (XY Mesh)
open Oct.Extremal (dev)

theorem transit_isom {V W : Type} [DecidableEq V] [DecidableEq W]
    {D : Complex V} {B : Complex W} {p : V → XY} {q : W → XY}
    (g : Polygon D) (e : IsoDisk D B (dev p) (dev q)) :
    Nonempty (Transit D p B q) := by
  have h := (e.polygon g).solid (dev q)
  refine ⟨⟨g.solid _,h,e.label,e.point,e.point_lab,
    fun x => congrArg Plane.pt (e.develop_point x),e.metric g (Rounded.ofPlane 0),e.wire_eq g id,
    fun x => ⟨e.rev.label x,e.rev.lab_inv x⟩,?_⟩⟩
  intro x
  refine ⟨e.rev.point x,congrArg Plane.pt (e.rev.develop_point x),?_⟩
  have b : e.point (e.rev.point x) = x := e.rev.point_inv x
  rw [b,h.test.refl]

theorem positive_model {V : Type} [DecidableEq V] {D : Complex V} {p : V → XY}
    (g : Polygon D) (hp : Positive D (dev p)) :
    ∃ (T : Mesh (Label D)) (q : Label D → XY),
      Positive T.faces (dev q) ∧ Nonempty (Transit D p T.faces q) := by
  have ne : D.Nonempty := by
    cases g with
    | start => exact singleton_nonempty _
    | ear => exact insert_nonempty _ _
  obtain ⟨a,ha⟩ := ne
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < a.card by rw [g.card a ha];decide)
  let _ : Nonempty (Label D) := ⟨⟨i,in_vertices ha hi⟩⟩
  obtain ⟨B,y,e,all,_⟩ := relabel_full D (dev p) (Equiv.refl (Label D))
  let q := fun j => (y j).pt
  let T : Mesh (Label D) := ⟨B,e.polygon g,fun j => all.symm ▸ mem_univ j⟩
  exact ⟨T,q,e.positive g hp,transit_isom (q:=q) g e⟩

end Oct.Lattice.Germ
