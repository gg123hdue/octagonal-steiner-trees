import MarkedSides

/-!
Gluing polygons along a boundary edge. The Grows rerooting lemma is used
in reverse. Vertex freshness and the incidence bound are proved before
the polygon is reconstructed.
-/
set_option autoImplicit false
namespace Oct.Marked
open Finset

variable {V : Type*} [DecidableEq V] {D L R B : Complex V} {e : Finset V}
  {p : V → Plane} {O P : Finset V → Finset (V × V)}

theorem Grows.along (g : Grows B R) (same : vertices L ∩ vertices R ⊆ vertices B) :
    Grows (L ∪ B) (L ∪ R) := by
  induction g with
  | same => exact .same
  | @more D a s w prev ha hs sa fw ih =>
    have old : vertices D ⊆ vertices (insert (insert w s) D) := vertex_mono (subset_insert _ _)
    have h₀ := ih (fun z hz => same (mem_inter.mpr
      ⟨(mem_inter.mp hz).1,old (mem_inter.mp hz).2⟩))
    have fr : w ∉ vertices (L ∪ D) := by
      rw [union_vertices]
      intro hit
      have wl := (mem_union.mp hit).resolve_right fw
      have wr : w ∈ vertices (insert (insert w s) D) := by rw [vertices_add];simp
      exact fw (vertex_mono prev.incl (same (mem_inter.mpr ⟨wl,wr⟩)))
    have eq : L ∪ insert (insert w s) D = insert (insert w s) (L ∪ D) := by ext;simp
    rw [eq]
    exact .more h₀ (mem_union_right _ ha) hs sa fr

omit [DecidableEq V] in
theorem Rim.two {a b : Finset V} (r : Rim L e)
    (ha : a ∈ L) (hb : b ∈ L) (ea : e ⊆ a) (eb : e ⊆ b) : a=b := by
  obtain ⟨_,_,_,u⟩ := r
  exact (u _ ha ea).trans (u _ hb eb).symm

theorem Rim.split {a b c s : Finset V} (r : Rim L e)
    (join : vertices L ∩ vertices R ⊆ e) (ce : e.card=2) (cs : s.card=2)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ R)
    (sa : s ⊆ a) (sb : s ⊆ b) (sc : s ⊆ c) : a=b := by
  have he : s ⊆ e := (subset_inter (sa.trans (in_vertices ha))
    (sc.trans (in_vertices hc))).trans join
  have eq := eq_of_subset_of_card_le he (by omega)
  subst e
  exact r.two ha hb sa sb

theorem polygon_join (l : Polygon L) (r : Polygon R)
    (rl : Rim L e) (rr : Rim R e) (ce : e.card=2)
    (join : vertices L ∩ vertices R ⊆ e) : Polygon (L ∪ R) := by
  have rev : vertices R ∩ vertices L ⊆ e := by rw [inter_comm];exact join
  have mesh : TriMesh (L ∪ R) := by
    refine ⟨fun a ha => (mem_union.mp ha).elim (l.card a) (r.card a),?_⟩
    intro s cs a ha b hb c hc sa sb sc
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb <;>
      rcases mem_union.mp hc with hc|hc
    · exact l.mesh.edge _ cs _ ha _ hb _ hc sa sb sc
    · exact Or.inl (rl.split join ce cs ha hb hc sa sb sc)
    · exact Or.inr (Or.inl (rl.split join ce cs ha hc hb sa sc sb))
    · exact Or.inr (Or.inr (rr.split rev ce cs hb hc ha sb sc sa))
    · exact Or.inr (Or.inr (rl.split join ce cs hb hc ha sb sc sa))
    · exact Or.inr (Or.inl (rr.split rev ce cs ha hc hb sa sc sb))
    · exact Or.inl (rr.split rev ce cs ha hb hc sa sb sc)
    · exact r.mesh.edge _ cs _ ha _ hb _ hc sa sb sc
  obtain ⟨a,ha,ea,_⟩ := rl
  obtain ⟨b,hb,eb,_⟩ := rr
  obtain ⟨w,wn,eq⟩ := exists_eq_insert_iff.mpr
    (show e ⊆ b ∧ e.card+1=b.card from ⟨eb,by rw [ce,r.card _ hb]⟩)
  have fresh : w ∉ vertices L := by
    intro hw
    have wr : w ∈ vertices R := in_vertices hb (by rw [← eq];simp)
    exact wn (join (mem_inter.mpr ⟨hw,wr⟩))
  have seed : Grows L (L ∪ {b}) := by
    have lhs : L ∪ {b} = insert b L := by ext;simp
    rw [lhs,← eq]
    exact .more .same ha ce ea fresh
  have next := (r.root_at hb).along (join.trans
    (show e ⊆ vertices ({b}:Complex V) by simpa [vertices] using eb))
  exact (seed.thenGrow next).finish l mesh

theorem Orientation.restrict (o : Orientation D p O) (sub : L ⊆ D) :
    Orientation L p O :=
  ⟨fun _ h => o.order _ (sub h),fun _ h _ k => o.separate _ (sub h) _ (sub k)⟩

theorem Orientation.glue (l : Orientation L p O) (r : Orientation R p P)
    (cross : ∀ a ∈ L, ∀ b ∈ R, Disjoint (O a) (P b)) : Valid (L ∪ R) p := by
  let U := fun a => if a ∈ L then O a else P a
  have side (a) (h : a ∈ L ∪ R) : (a ∈ L ∧ U a = O a) ∨ (a ∈ R ∧ U a=P a) := by
    by_cases k : a ∈ L
    · exact Or.inl ⟨k,ite_eq_left k⟩
    · exact Or.inr ⟨(mem_union.mp h).resolve_left k,ite_eq_right k⟩
  refine ⟨U,⟨?_,?_⟩⟩
  · intro a ha
    rcases side a ha with ⟨h,eq⟩|⟨h,eq⟩
    · rw [eq];exact l.order _ h
    · rw [eq];exact r.order _ h
  · intro a ha b hb ne
    rcases side a ha with ⟨h,eq⟩|⟨h,eq⟩ <;>
      rcases side b hb with ⟨k,e⟩|⟨k,e⟩ <;> rw [eq,e]
    · exact l.separate _ h _ k ne
    · exact cross _ h _ k
    · exact (cross _ k _ h).symm
    · exact r.separate _ h _ k ne

end Oct.Marked
