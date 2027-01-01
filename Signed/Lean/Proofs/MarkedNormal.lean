import MarkedPenalty

/-!
Eliminate internal longest flat sides by minimizing a strictly decreasing
quantity over the finite set of all triangulations on the original labels.
The only remaining obstructions to a positive disk are a zero edge or a
flat triangle whose long side is a boundary edge.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane}

def ZeroSide (D : Complex V) (p : V → Plane) : Prop :=
  ∃ a ∈ D, ∃ i ∈ a, ∃ j ∈ a, i≠j ∧ p i=p j

def FlatRim (D : Complex V) (p : V → Plane) : Prop :=
  ∃ i j v, tri i j v ∈ D ∧ Rim D {i,j} ∧ ∃ t ∈ Set.Ioo (0:ℝ) 1,
    p v = line (p i) (p j) t

theorem improve_or_rim (g : Polygon D) (valid : Valid D p) (nz : NoZero D p)
    (bad : ¬ Positive D p) :
    FlatRim D p ∨ ∃ B, SameDisk D B p ∧ Valid B p ∧ defects p B < defects p D := by
  have existsFlat : ∃ a ∈ D, Flat p a := by
    by_contra! hf
    exact bad (valid.positive g hf)
  obtain ⟨a,ha,flat⟩ := existsFlat
  let F := D.filter (Flat p)
  have ne : F.Nonempty := ⟨a,mem_filter.mpr ⟨ha,flat⟩⟩
  obtain ⟨b,hb,best⟩ := F.exists_max_image (perimeter p) ne
  obtain ⟨hd,hf⟩ := mem_filter.mp hb
  obtain ⟨i,j,v,eq,b₁,b₂⟩ := longest p (g.card _ hd)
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
  have q : Quad D p i j u v t := ⟨g,ha,hd,diff,ht,ev⟩
  exact ⟨_,q.same,q.valid valid,q.descent nz (fun h => best _ (mem_filter.mpr ⟨ha,h⟩))⟩

theorem normal_form (g : Polygon D) (valid : Valid D p) :
    ∃ B : Complex V, SameDisk D B p ∧ Valid B p ∧
      (Positive B p ∨ ZeroSide B p ∨ (NoZero B p ∧ FlatRim B p)) := by
  let family := (vertices D).powerset.powerset.filter fun B => SameDisk D B p ∧ Valid B p
  have member {B : Complex V} (h : SameDisk D B p) (ok : Valid B p) : B ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,h,ok⟩
    intro a ha
    rw [mem_powerset,h.boundary.same]
    exact in_vertices ha
  have ne : family.Nonempty := ⟨_,member (SameDisk.refl g p) valid⟩
  obtain ⟨B,hb,least⟩ := family.exists_min_image (defects p) ne
  obtain ⟨_,same,ok⟩ := mem_filter.mp hb
  refine ⟨B,same,ok,?_⟩
  by_cases pos : Positive B p
  · exact Or.inl pos
  right
  by_cases zero : ZeroSide B p
  · exact Or.inl zero
  have nz : NoZero B p := fun a ha i hi j hj ne e => zero ⟨a,ha,i,hi,j,hj,ne,e⟩
  refine Or.inr ⟨nz,?_⟩
  rcases improve_or_rim same.disk ok nz pos with rim|⟨C,hc,vc,lt⟩
  · exact rim
  · exact (not_le.mpr lt (least C (member (same.trans hc) vc))).elim

theorem positive_representative (g : Polygon D) (valid : Valid D p)
    (nozero : ∀ B, SameDisk D B p → Valid B p → ¬ ZeroSide B p)
    (norim : ∀ B, SameDisk D B p → Valid B p → NoZero B p → ¬ FlatRim B p) :
    ∃ B : Complex V, SameDisk D B p ∧ Valid B p ∧ Positive B p := by
  obtain ⟨B,h,v,q⟩ := normal_form g valid
  rcases q with pos|z|⟨n,r⟩
  · exact ⟨B,h,v,pos⟩
  · exact (nozero B h v z).elim
  · exact (norim B h v n r).elim

end Oct.Marked
