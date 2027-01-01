import BridgeDivide
/-! Extract a list of distinct indexed edges in arbitrary orientations, retaining every other occurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked


variable {I X : Type} [Fintype I] {d : X → X → ℝ} {A : Finset X}
  {E : I → X × X} {l : List I} {k : List (X × X)} {i j : I} {x y : X}

def Joins (E : I → X × X) (i : I) (x y : X) : Prop := E i=(x,y) ∨ E i=(y,x)

omit [Fintype I] in
theorem Joins.rev (h : Joins E i x y) : Joins E i y x := h.symm

def Extract (d : X → X → ℝ) (A : Finset X) (E : I → X × X)
    (l : List I) (k : List (X × X)) : Prop :=
  ∃ R : List I, (l ++ R).Perm Finset.univ.toList ∧ Least d A (k ++ R.map E)

theorem Extract.first (h : Least d A (Finset.univ.toList.map E)) : Extract d A E [] [] :=
  ⟨_,List.Perm.refl _,h⟩

theorem Extract.pick (h : Extract d A E l k) (new : i ∉ l) (step : Joins E i x y) :
    Extract d A E (i::l) ((x,y)::k) := by
  classical
  obtain ⟨R,p,best⟩ := h
  have mem := (List.mem_append.mp (p.mem_iff.mpr (show i ∈ Finset.univ.toList by simp))).resolve_left new
  have front := List.perm_cons_erase mem
  refine ⟨R.erase i, List.perm_middle.symm.trans ((front.symm.append_left l).trans p),?_⟩
  have n := best.perm ((front.map E).append_left k)
  rw [List.map_cons] at n
  have result := n.perm List.perm_middle
  rcases step with eq|eq
  · rw [eq] at result
    exact result
  · rw [eq] at result
    exact result.swap

theorem Extract.finish (h : Extract d A E l k) :
    ∃ R, Least d A (k ++ R) ∧
      (∀ i, i ∉ l → E i ∈ R) ∧ ∀ e ∈ R, ∃ i, i ∉ l ∧ E i=e := by
  obtain ⟨R,p,best⟩ := h
  refine ⟨R.map E,best,?_,?_⟩
  · intro i new
    have a := List.mem_append.mp (p.mem_iff.mpr (show i ∈ Finset.univ.toList by simp))
    exact List.mem_map.mpr ⟨i,a.resolve_left new,rfl⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have nd := p.nodup_iff.mpr (Finset.nodup_toList _)
    exact ⟨i,fun m => (List.nodup_append.mp nd).2.2 i m i hi rfl,rfl⟩

theorem Extract.unique (h : Extract d A E [] []) (a : Joins E i x y)
    (b : Joins E j x y) (pos : 0 < d x y) : i=j := by
  by_contra ne
  obtain ⟨R,best,mem,_⟩ := (h.pick (by simp) a).finish
  have f := mem j (by simp [Ne.symm ne])
  apply best.indispensable pos
  rcases b with eq|eq
  · rw [eq] at f
    exact linked_edge f
  · rw [eq] at f
    exact (linked_edge f).symm

end Oct.Bridge.Rooted
