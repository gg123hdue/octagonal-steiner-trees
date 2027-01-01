import OctLatticeChart
import MarkedRealize

/-!
Connectivity, integer positions and headings on an actual ear-built marked polygon.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Finset Marked

variable {V : Type*} [DecidableEq V] {D : Complex V}

/-- Incidence in a common triangle refers to abstract labels. -/
def Side (D : Complex V) (x y : V) : Prop :=
  x ≠ y ∧ ∃ a ∈ D, x ∈ a ∧ y ∈ a

theorem Side.src {x y : V} (h : Side D x y) : x ∈ vertices D := by
  obtain ⟨_,a,ha,hx,_⟩ := h
  exact mem_vertices.mpr ⟨a,ha,hx⟩

omit [DecidableEq V] in
theorem Side.rev {x y : V} (h : Side D x y) : Side D y x := by
  obtain ⟨hn,a,ha,hx,hy⟩ := h
  exact ⟨hn.symm,a,ha,hy,hx⟩

theorem Side.more {a : Finset V} {x y : V} (h : Side D x y) : Side (insert a D) x y := by
  obtain ⟨hn,b,hb,hx,hy⟩ := h
  exact ⟨hn,b,mem_insert_of_mem hb,hx,hy⟩

theorem covers_side (d : Polygon D) {x : V} (hx : x ∈ vertices D) :
    ∃ y, Side D x y := by
  obtain ⟨a,ha,hx⟩ := mem_vertices.mp hx
  have he : (a.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx,d.card a ha]; decide)
  obtain ⟨y,hy⟩ := he
  exact ⟨y,(mem_erase.mp hy).1.symm,a,ha,hx,(mem_erase.mp hy).2⟩

private theorem triangle_reach {E : V → V → Prop} {i j a b c x y : V}
    (h : Along E i j a b) (ha : E a c) (hb : E b c)
    (hx : x ∈ ({a,b,c} : Finset V)) (hy : y ∈ ({a,b,c} : Finset V)) (hn : x ≠ y) :
    Along E i j x y := by
  have u := h.across ha hb
  have v := h.rev.across hb ha
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | exact (hn rfl).elim | exact h | exact h.rev | exact u | exact u.rev | exact v | exact v.rev

/-- Gluing one ear propagates reachability from its old side to its two
new sides. The ambient relation may be any fixed supergraph. -/
theorem polygon_reach (d : Polygon D) {E : V → V → Prop}
    (cover : ∀ x y, Side D x y → E x y) :
    ∃ i j k, Side D i j ∧ Side D i k ∧ Side D j k ∧
      ∀ x y, Side D x y → Along E i j x y := by
  induction d with
  | @start a ha =>
    obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp ha
    have u : Side {{i,j,k}} i j := ⟨hij,_,mem_singleton_self _,by simp,by simp⟩
    have v : Side {{i,j,k}} i k := ⟨hik,_,mem_singleton_self _,by simp,by simp⟩
    have w : Side {{i,j,k}} j k := ⟨hjk,_,mem_singleton_self _,by simp,by simp⟩
    refine ⟨i,j,k,u,v,w,?_⟩
    rintro x y ⟨hn,s,hs,hx,hy⟩
    rw [mem_singleton.mp hs] at hx hy
    exact triangle_reach .start (cover i k v) (cover j k w) hx hy hn
  | @ear D a e v _ ha he sub _ fresh ih =>
    obtain ⟨i,j,k,u,w,z,old⟩ := ih (fun x y h => cover x y h.more)
    refine ⟨i,j,k,u.more,w.more,z.more,?_⟩
    obtain ⟨b,c,hbc,rfl⟩ := card_eq_two.mp he
    have hbc' : Side D b c := ⟨hbc,a,ha,sub (by simp),sub (by simp)⟩
    have h₁ : b ≠ v := fun q => fresh (q ▸ hbc'.src)
    have h₂ : c ≠ v := fun q => fresh (q ▸ hbc'.rev.src)
    have hb := cover b v ⟨h₁,_,mem_insert_self _ _,by simp,by simp⟩
    have hc := cover c v ⟨h₂,_,mem_insert_self _ _,by simp,by simp⟩
    rintro x y ⟨hn,s,hs,hx,hy⟩
    rcases mem_insert.mp hs with rfl|hs
    · exact triangle_reach (old b c hbc') hb hc
        (by simp only [mem_insert,mem_singleton] at hx ⊢; tauto)
        (by simp only [mem_insert,mem_singleton] at hy ⊢; tauto) hn
    · exact old x y ⟨hn,s,hs,hx,hy⟩

variable {ι : Type*}

omit [DecidableEq V] in
theorem Along.relabel {F : V → V → Prop} {E : ι → ι → Prop}
    {i j x y : V} (h : Along F i j x y) (f : V → ι)
    (map : ∀ a b, F a b → E (f a) (f b)) : Along E (f i) (f j) (f x) (f y) := by
  induction h with
  | start => exact .start
  | rev _ ih => exact ih.rev
  | across _ ha hb ih => exact ih.across (map _ _ ha) (map _ _ hb)

/-- Allows a numbering of the marks by any type. -/
theorem polygon_patch (d : Polygon D) (f : V → ι) {E : ι → ι → Prop}
    (onto : ∀ i, ∃ x ∈ vertices D, f x = i)
    (map : ∀ x y, Side D x y → E (f x) (f y))
    (lift : ∀ i j, E i j → ∃ x y, Side D x y ∧ f x = i ∧ f y = j) :
    ∃ i j k, Patch E i j k := by
  obtain ⟨i,j,k,u,v,w,reach⟩ := polygon_reach d (E:=Side D) fun _ _ h => h
  refine ⟨f i,f j,f k,map _ _ u,map _ _ v,map _ _ w,?_,?_⟩
  · intro a
    obtain ⟨x,hx,rfl⟩ := onto a
    obtain ⟨y,hy⟩ := covers_side d hx
    exact ⟨_,map _ _ hy⟩
  · intro a b h
    obtain ⟨x,y,hxy,rfl,rfl⟩ := lift a b h
    exact (reach _ _ hxy).relabel f map

def link (D : Complex V) (i j : Label D) := Side D i.val j.val

theorem labelled_patch (d : Polygon D) : ∃ i j k, Patch (link D) i j k := by
  obtain ⟨i,_,_,h,_⟩ := polygon_reach d (E:=Side D) fun _ _ h => h
  let f (x : V) : Label D := if hx : x ∈ vertices D then ⟨x,hx⟩ else ⟨i,h.src⟩
  have val (x : V) (ha : x ∈ vertices D) : (f x).val = x := by simp [f,ha]
  refine polygon_patch d f ?_ ?_ ?_
  · intro j
    exact ⟨j.val,j.property,Subtype.ext (val _ j.property)⟩
  · intro a b hab
    unfold link
    rw [val _ hab.src,val _ hab.rev.src]
    exact hab
  · intro a b hab
    exact ⟨a.val,b.val,hab,Subtype.ext (val _ a.property),Subtype.ext (val _ b.property)⟩

def placed (D : Complex V) (p : V → Plane) (i : Label D) := (p i.val).pt

/-- The only metric assumption is unit length on actual triangle sides. -/
theorem polygon_chart (d : Polygon D) {p : V → Plane}
    (unit : ∀ i j, Side D i j → dist (p i) (p j) = 1) :
    ∃ i, Nonempty (Chart (link D) (placed D p) i) := by
  obtain ⟨i,j,k,h⟩ := labelled_patch d
  exact ⟨i,h.chart (fun a b hab => unit _ _ (Side.rev hab))⟩

end
end Oct.Lattice
