import MarkedThread

/-! Finite descent within the class of triangulations carrying the same
network. Neither test extremizes the network itself. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical
open Oct.Extremal (dev)

variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Motion.XY} {q : V}

theorem thread_or_rim (g : Polygon D) (valid : Valid D (dev p)) (nz : NoZero D (dev p))
    (bad : ¬ Positive D (dev p)) :
    FlatRim D (dev p) ∨ ∃ B, Thread D B p ∧ Valid B (dev p) ∧ defects (dev p) B < defects (dev p) D := by
  have existsFlat : ∃ a ∈ D, Flat (dev p) a := by
    by_contra! hf
    exact bad (valid.positive g hf)
  obtain ⟨a,ha,flat⟩ := existsFlat
  let F := D.filter (Flat (dev p))
  have ne : F.Nonempty := ⟨a,mem_filter.mpr ⟨ha,flat⟩⟩
  obtain ⟨b,hb,best⟩ := F.exists_max_image (perimeter (dev p)) ne
  obtain ⟨hd,hf⟩ := mem_filter.mp hb
  obtain ⟨i,j,v,eq,b₁,b₂⟩ := longest (dev p) (g.card _ hd)
  obtain ⟨t,ht,ev⟩ := nz.between g hd eq hf b₁ b₂
  subst b
  by_cases rim : Rim D {i,j}
  · exact Or.inl ⟨i,j,v,hd,rim,t,ht,ev⟩
  right
  have e : ({i,j} : Finset V) ⊆ tri i j v := by rw [← tri_ends]; exact subset_insert _ _
  obtain ⟨a,ha,hit,other⟩ : ∃ a ∈ D, ({i,j} : Finset V) ⊆ a ∧ a ≠ tri i j v := by
    by_contra! no
    exact rim ⟨_,hd,e,no⟩
  obtain ⟨ij,_,_⟩ := three_distinct (i:=i) (j:=j) (k:=v) (g.card _ hd) rfl
  have ct : ({i,j} : Finset V).card + 1 = a.card := by rw [g.card _ ha];simp [ij]
  obtain ⟨u,_,eu⟩ := exists_eq_insert_iff.mpr ⟨hit,ct⟩
  rw [tri_ends] at eu
  subst a
  have diff : u≠v := fun e => other (e ▸ rfl)
  have q : Quad D (dev p) i j u v t := ⟨g,ha,hd,diff,ht,ev⟩
  exact ⟨_,q.thread,q.valid valid,q.descent nz (fun h => best _ (mem_filter.mpr ⟨ha,h⟩))⟩

theorem thread_form (g : Polygon D) (valid : Valid D (dev p)) :
    ∃ B : Complex V, Thread D B p ∧ Valid B (dev p) ∧
      (Positive B (dev p) ∨ ZeroSide B (dev p) ∨ (NoZero B (dev p) ∧ FlatRim B (dev p))) := by
  let family := (vertices D).powerset.powerset.filter fun B => Thread D B p ∧ Valid B (dev p)
  have member {B : Complex V} (h : Thread D B p) (ok : Valid B (dev p)) : B ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,h,ok⟩
    intro a ha
    rw [mem_powerset,h.same.boundary.same]
    exact in_vertices ha
  have ne : family.Nonempty := ⟨_,member (Thread.refl g p) valid⟩
  obtain ⟨B,hb,least⟩ := family.exists_min_image (defects (dev p)) ne
  obtain ⟨_,same,ok⟩ := mem_filter.mp hb
  refine ⟨B,same,ok,?_⟩
  by_cases pos : Positive B (dev p)
  · exact Or.inl pos
  right
  by_cases zero : ZeroSide B (dev p)
  · exact Or.inl zero
  have nz : NoZero B (dev p) := fun a ha i hi j hj ne e => zero ⟨a,ha,i,hi,j,hj,ne,e⟩
  refine Or.inr ⟨nz,?_⟩
  rcases thread_or_rim same.same.disk ok nz pos with rim|⟨C,hc,vc,lt⟩
  · exact rim
  · exact (not_le.mpr lt (least C (member (same.trans hc) vc))).elim

theorem thread_straighten (g : Polygon D) (h : Positive D (dev p)) (sector : Sector (vertices D) (dev p) q) :
    ∃ B : Complex V, Thread D B p ∧ Positive B (dev p) ∧ LeftFree B (dev p) q := by
  let family := (vertices D).powerset.powerset.filter fun B => Thread D B p ∧ Positive B (dev p)
  have member {B : Complex V} (s : Thread D B p) (ok : Positive B (dev p)) : B ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,s,ok⟩
    intro a ha
    rw [mem_powerset,s.same.boundary.same]
    exact in_vertices ha
  have ne : family.Nonempty := ⟨_,member (Thread.refl g p) h⟩
  obtain ⟨B,hb,least⟩ := family.exists_min_image (fun B => (spokes B q).card) ne
  obtain ⟨_,same,ok⟩ := mem_filter.mp hb
  refine ⟨B,same,ok,?_⟩
  rw [same.same.boundary.same] at sector
  intro a b c r t
  by_contra! left
  have outer := sector a r.labels.2.1 b r.labels.2.2 c t.labels.2.2 r.area t.area
  have z : Cross B (dev p) q b c a :=
    ⟨same.same.disk,t.face,by rw [tri_tail];exact r.face,
      ⟨t.area,by rw [← turn_rotate];exact r.area,outer,left⟩⟩
  exact (not_le.mpr z.descent) (least _ (member (same.trans z.thread) (z.positive ok)))

end Oct.Marked
