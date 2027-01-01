import OctLatticeListing

/-!
One-based spoke lists, oriented faces and the uniqueness of an incident triangle.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Bridge (nextAt prevAt)

variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {L : Listing D}

structure Fans (L : Listing D) (p : V → Plane) where
  rays : ℕ → List V
  mid : ℕ → List V
  valid : ∀ i, rays i ≠ [] → ValidKey (count D) i
  star : ∀ i, ValidKey (count D) i → Star D p (L.key i) (rays i)
  shape : ∀ i, ValidKey (count D) i → rays i =
    L.key (nextAt (count D) i)::(mid i++[L.key (prevAt (count D) i)])

theorem fans_exist (d : Polygon D) (h : Regular D p) (f : L.Forward p) :
    Nonempty (Fans L p) := by
  classical
  have all (i : ℕ) : ∃ u v : List V,
      (u ≠ [] → ValidKey (count D) i) ∧
      (ValidKey (count D) i → Star D p (L.key i) u ∧
        u = L.key (nextAt (count D) i)::(v++[L.key (prevAt (count D) i)])) := by
    by_cases hi : ValidKey (count D) i
    · obtain ⟨w,g⟩ := L.star d h f hi
      exact ⟨_,w,fun _ => hi,fun _ => ⟨g,rfl⟩⟩
    · exact ⟨[],[],fun k => (k rfl).elim,fun k => (hi k).elim⟩
  choose u v e g using all
  exact ⟨⟨u,v,e,fun i h => (g i h).1,fun i h => (g i h).2⟩⟩

namespace Fans
variable (S : Fans L p) {i j a b : ℕ} {x : V}

def starAt (i : ℕ) := (S.rays i).map L.index

theorem labels (hi : ValidKey (count D) i) :
    S.starAt i = nextAt (count D) i ::
      ((S.mid i).map L.index ++ [prevAt (count D) i]) := by
  rw [starAt,S.shape i hi,List.map_cons,List.map_append,List.map_singleton,
    L.atKey _ hi.next,L.atKey _ hi.prev]

theorem incident (hx : x ∈ S.rays i) :
    ValidKey (count D) i ∧ Side D (L.key i) x := by
  have hi := S.valid i (List.ne_nil_of_mem hx)
  exact ⟨hi,((S.star i hi).spoke x).mp hx⟩

theorem key_at (hx : x ∈ S.rays i) : L.key (L.index x) = x :=
  L.atVertex x (S.incident hx).2.rev.src

theorem number (h : j ∈ S.starAt i) :
    ValidKey (count D) i ∧ ValidKey (count D) j ∧ Side D (L.key i) (L.key j) := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  obtain ⟨hi,he⟩ := S.incident hx
  rw [L.atVertex _ he.rev.src]
  exact ⟨hi,L.range _ he.rev.src,he⟩

theorem face (h : Bridge.successive (S.starAt i) a b) :
    Left D p (L.key i) (L.key a) (L.key b) := by
  obtain ⟨u,v,he,rfl,rfl⟩ := Consec.lift (l:=S.rays i) (f:=L.index) (a:=a) (b:=b) h
  rw [S.key_at he.first,S.key_at he.second]
  exact ((S.star i (S.incident he.first).1).face u v).mp he

theorem third (reg : Regular D p) (h : Bridge.successive (S.starAt i) j a)
    (g : Bridge.successive (S.starAt j) b i) : a=b := by
  have ha := (S.number (i:=i) (j:=a) (Consec.second h)).2.1
  have hb := (S.number (i:=j) (j:=b) (Consec.first g)).2.1
  exact L.inj ha hb (reg.unique (S.face h) (S.face g).rotate.rotate)

theorem vertices_at :
    (S.starAt i).map L.key = S.rays i := by
  rw [starAt,List.map_map]
  exact List.map_congr_left (fun _ hx => S.key_at hx) |>.trans (List.map_id _)

theorem nodup (hi : ValidKey (count D) i) : ((S.starAt i).map L.name).Nodup := by
  have nd := (S.star i hi).nd
  rw [starAt,List.map_map]
  exact nd.map_on (by
    intro x hx y hy h
    have he := congrArg Subtype.val h
    change L.key (L.index x) = L.key (L.index y) at he
    rwa [S.key_at hx,S.key_at hy] at he)

theorem covers {z : Label D} (hi : ValidKey (count D) i)
    (h : Side D (L.key i) z.val) : z ∈ (S.starAt i).map L.name := by
  refine List.mem_map.mpr ⟨L.index z.val,?_,L.inverse z.property⟩
  exact List.mem_map.mpr ⟨z.val,((S.star i hi).spoke _).mpr h,rfl⟩

end Fans

end
end Oct.Lattice
