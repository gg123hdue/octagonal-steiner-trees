import OctDiskHome

/-! Fixed coloured trees on weak octagonal disks. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Finset Oct.Lattice.Assembly
open scoped Classical

variable {V : Type} [DecidableEq V] {D : Complex V}
    {p : V → Vec} {S : Finset (Label D)}

theorem signed_to_disk (r : SignedCase S.card) (g : Polygon D)
    (pos : Positive D (dev p)) (many : 3 ≤ S.card)
    (h : Clear D S p) (high : cost D S p ≤ Oct.alpha * plain D S p) :
    Single (S.image (fun i => dev p i.val)) := by
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < S.card by omega)
  have ne : Nonempty (Label D) := ⟨o⟩
  obtain ⟨M,ft,dc,a,size,img⟩ := disk_home S ho
  obtain ⟨B,w,e,full,id⟩ := relabel_full D (dev p) (Equiv.refl (Label D))
  let T := Mesh.mk B (e.polygon g) (fun i => by rw [full];simp)
  let q := fun i => (w i).pt
  let d : IsoDisk D T.faces (dev p) (dev q) := e
  have same : d.label = T.idx := by
    funext i
    exact Subtype.ext (id i)
  obtain ⟨positive,clear,bill,marks⟩ := renamed_marks g
    (B:=T.faces) (q:=q) d pos h high
  rw [same] at clear bill marks
  have un : S.image T.idx = anchors T a := by rw [anchors,endsAt,img]
  rw [un] at clear bill marks
  rw [←marks]
  exact signed_to_mesh r (by omega) size positive clear bill

end Oct.FixedType
