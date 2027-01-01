import OctLatticeGap
import MarkedPositive
import MarkedOrient
import MarkedBoundary

/-!
Oriented incidence in a positive unit triangle mesh, even with repeated images.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset

variable {V : Type*} [DecidableEq V] {D D' : Complex V} {p : V → Plane}
    {i j k l : V}

def Left (D : Complex V) (p : V → Plane) (i j k : V) : Prop :=
  ({i,j,k} : Finset V) ∈ D ∧ 0 < Marked.turn (p i) (p j) (p k)

def Exposed (D : Complex V) (p : V → Plane) (i j : V) : Prop :=
  (∃ k, Left D p i j k) ∧ ¬∃ k, Left D p j i k

/-- Only the one-sided incidence implied by local injectivity is needed
after the initial geometric argument. -/
structure Regular (D : Complex V) (p : V → Plane) : Prop extends UnitMesh D p where
  unique : ∀ {i j k l}, Left D p i j k → Left D p i j l → k=l

theorem tri_rotate (i j k : V) : ({j,k,i} : Finset V) = {i,j,k} := by
  ext z
  simp only [mem_insert,mem_singleton]
  tauto

theorem Left.rotate (h : Left D p i j k) : Left D p j k i := by
  exact ⟨by rw [tri_rotate]; exact h.1,by rw [turn_rotate]; exact h.2⟩

theorem Left.not_rev (h : Left D p i j k) : ¬Left D p j i k := by
  intro h'
  have hm := h'.2
  rw [turn_rev] at hm
  linarith [h.2]

theorem Left.extend (h : Left D p i j k) (sub : D ⊆ D') : Left D' p i j k :=
  ⟨sub h.1,h.2⟩

theorem UnitMesh.tri (h : UnitMesh D p) (hf : ({i,j,k} : Finset V) ∈ D) :
    UnitTri ((p j).pt-(p i).pt) ((p k).pt-(p i).pt) := by
  obtain ⟨a,b,c⟩ := three_distinct (h.size _ hf) rfl
  refine ⟨h.unit j i ⟨a.symm,_,hf,by simp,by simp⟩,
    h.unit k i ⟨b.symm,_,hf,by simp,by simp⟩,?_⟩
  rw [sub_sub_sub_cancel_right]
  exact h.unit k j ⟨c.symm,_,hf,by simp,by simp⟩

theorem UnitMesh.choose_order (h : UnitMesh D p) (hf : ({i,j,k} : Finset V) ∈ D) :
    Left D p i j k ∨ Left D p j i k := by
  have hn : Marked.turn (p i) (p j) (p k) ≠ 0 := (h.tri hf).det_ne
  rcases lt_or_gt_of_ne hn with hn|hn
  · exact Or.inr ⟨by rw [insert_comm]; exact hf,by rw [turn_rev]; linarith⟩
  · exact Or.inl ⟨hf,hn⟩

def aligned (ε : Bool) (p : V → Plane) (i : V) : Plane :=
  ⟨reflect ε (p i).pt⟩

omit [DecidableEq V] in
theorem UnitMesh.aligned (h : UnitMesh D p) (ε : Bool) :
    UnitMesh D (aligned ε p) := by
  refine ⟨h.size,?_⟩
  intro x y e
  rw [Plane.dist_def,Lattice.aligned,Lattice.aligned]
  change N (reflect ε (p x).pt - reflect ε (p y).pt) = 1
  rw [← reflect_sub,N_reflect]
  exact h.unit _ _ e

theorem regular (h : UnitMesh D p) (pos : Positive D p) (ε : Bool) :
    Regular D (aligned ε p) := by
  have he := h.aligned ε
  refine ⟨he,?_⟩
  intro i j k l ha hb
  have hk := ha.1
  have hl := hb.1
  have hij := (three_distinct (h.size _ hk) rfl).1
  have ht := third_unique (he.tri hk) (he.tri hl) ha.2 hb.2
  have same := sub_left_inj.mp ht
  have eq : p k = p l :=
    Plane.ext (by simpa only [aligned,reflect_twice] using congrArg (reflect ε) same)
  let x : Label D := ⟨k,in_vertices hk (by simp)⟩
  let y : Label D := ⟨l,in_vertices hl (by simp)⟩
  have ha' : Adjacent {i,j,k} {i,j,l} := Or.inr
    ⟨{i,j},by simp [hij],by simp,by simp⟩
  have hh : asPoint D x = asPoint D y := pos ⟨_,hk⟩ ⟨_,hl⟩ ha' _ (dirac_mem (by simp [x]))
    _ (dirac_mem (by simp [y])) (by rw [develop_vertex,develop_vertex]; exact eq)
  by_contra hx
  have hw := congrArg (fun w : Point D => w.val k) hh
  simp [asPoint,x,y,dirac,hx] at hw

theorem Regular.sub (h : Regular D p) (sub : D' ⊆ D) : Regular D' p :=
  ⟨⟨fun _ hw => h.size _ (sub hw),
     fun x y ⟨e,a,ha,hx,hy⟩ => h.unit x y ⟨e,a,sub ha,hx,hy⟩⟩,
    fun a b => h.unique (a.extend sub) (b.extend sub)⟩

theorem Regular.side (h : Regular D p) (e : Left D p i j k) : Side D i j :=
  ⟨(three_distinct (h.size _ e.1) rfl).1,_,e.1,by simp,by simp⟩

theorem Left.third_eq {w : V} (h : Left D p i j k) (g : Left D p j i w)
    (n : ({i,j,k} : Finset V).card = 3) (he : ({i,j,k} : Finset V) = {j,i,w}) : False := by
  have hi : w ∈ ({i,j,k} : Finset V) := by rw [he]; simp
  have hne := three_distinct n he
  have e : w=k := by
    simp only [mem_insert,mem_singleton] at hi
    exact (hi.resolve_left hne.2.2.symm).resolve_left hne.2.1.symm
  exact h.not_rev (e ▸ g)

theorem incident_form {s : Finset V} (n : s.card=3) (hij : i ≠ j)
    (sub : ({i,j} : Finset V) ⊆ s) : ∃ k, s = {i,j,k} := by
  have hi := sub (by simp : i ∈ ({i,j} : Finset V))
  have hj := sub (by simp : j ∈ ({i,j} : Finset V))
  have hy : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
  obtain ⟨k,hk⟩ := card_eq_one.mp (show ((s.erase i).erase j).card = 1 by
    rw [card_erase_of_mem hy,card_erase_of_mem hi,n])
  exact ⟨k,by rw [← hk,insert_erase hy,insert_erase hi]⟩

theorem Regular.outward (h : Regular D p) (hk : Left D p i j k)
    (rim : Marked.Rim D {i,j}) : Exposed D p i j := by
  refine ⟨⟨k,hk⟩,?_⟩
  rintro ⟨w,hw⟩
  obtain ⟨_,_,_,only⟩ := rim
  exact hk.third_eq hw (h.size _ hk.1)
    ((only _ hk.1 (by simp)).trans (only _ hw.1 (by intro z hz; simp only [mem_insert,mem_singleton] at hz ⊢; tauto)).symm)

theorem Regular.select (h : Regular D p) (hij : i ≠ j) (rim : Marked.Rim D {i,j}) :
    Exposed D p i j ∨ Exposed D p j i := by
  have keep := rim
  obtain ⟨a,ha,sub,_⟩ := rim
  obtain ⟨k,rfl⟩ := incident_form (h.size a ha) hij sub
  rcases h.choose_order ha with u|v
  · exact Or.inl (h.outward u keep)
  · exact Or.inr (h.outward v (by rw [Finset.pair_comm]; exact keep))

theorem Regular.free (h : Regular D p) (e : Exposed D p i j) : Marked.Rim D {i,j} := by
  obtain ⟨⟨k,hk⟩,he⟩ := e
  refine ⟨_,hk.1,by simp,?_⟩
  intro a ha sub
  obtain ⟨l,rfl⟩ := incident_form (h.size a ha) (h.side hk).1 sub
  rcases h.choose_order ha with u|v
  · rw [h.unique hk u]
  · exact (he ⟨l,v⟩).elim

end
end Oct.Lattice
