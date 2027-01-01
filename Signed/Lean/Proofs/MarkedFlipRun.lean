import MarkedThreadForm

/-! Keep the actual sequence of directed flips used in the normalization.
Every replaced flat face has maximal perimeter among the current flat faces. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical
open Oct.Extremal (dev)

variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Motion.XY} {q : V}

inductive FlipRun (p : V → Motion.XY) : Complex V → Complex V → Prop
  | refl (D : Complex V) (g : Polygon D) : FlipRun p D D
  | more {D B : Complex V} {i j u v : V} {t : ℝ} (prev : FlipRun p D B)
      (q : Quad B (dev p) i j u v t) (nz : NoZero B (dev p))
      (cover : ∀ a ∈ B, Flat (dev p) a → perimeter (dev p) a ≤ perimeter (dev p) (tri i j v)) :
      FlipRun p D (revised B i j u v)

theorem FlipRun.thread {B : Complex V} (h : FlipRun p D B) : Thread D B p := by
  induction h with
  | refl g => exact Thread.refl g p
  | more _ q _ _ ih => exact ih.trans q.thread

theorem FlipRun.step {C : Complex V} (prev : FlipRun p C D) (g : Polygon D) (valid : Valid D (dev p)) (nz : NoZero D (dev p))
    (bad : ¬ Positive D (dev p)) :
    FlatRim D (dev p) ∨ ∃ B, FlipRun p C B ∧ Valid B (dev p) ∧ defects (dev p) B < defects (dev p) D := by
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
  exact ⟨_,prev.more q nz (fun _ ha hf => best _ (mem_filter.mpr ⟨ha,hf⟩)),q.valid valid,q.descent nz (fun h => best _ (mem_filter.mpr ⟨ha,h⟩))⟩

theorem flip_form (g : Polygon D) (valid : Valid D (dev p)) :
    ∃ B : Complex V, FlipRun p D B ∧ Valid B (dev p) ∧
      (Positive B (dev p) ∨ ZeroSide B (dev p) ∨ (NoZero B (dev p) ∧ FlatRim B (dev p))) := by
  let family := (vertices D).powerset.powerset.filter fun B => FlipRun p D B ∧ Valid B (dev p)
  have member {B : Complex V} (h : FlipRun p D B) (ok : Valid B (dev p)) : B ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,h,ok⟩
    intro a ha
    rw [mem_powerset,h.thread.same.boundary.same]
    exact in_vertices ha
  have ne : family.Nonempty := ⟨_,member (FlipRun.refl D g) valid⟩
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
  rcases same.step same.thread.same.disk ok nz pos with rim|⟨C,hc,vc,lt⟩
  · exact rim
  · exact (not_le.mpr lt (least C (member hc vc))).elim

end Oct.Marked
