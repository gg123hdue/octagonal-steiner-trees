import MarkedGains
import MarkedEqCap

/-! Minimize the number of labels before imposing the radius cap.
This step operates on actual finite witnesses and uses no limit or
compactness assumption. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.MST Oct.Arbor Oct.Margin Oct.Lattice
open scoped Classical
variable {V M J W : Type} [DecidableEq V] [DecidableEq W] [Fintype M] [Fintype J]
  {A : Tree M J} {T : Mesh V} {a : Option M ↪ V}
  {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {U : Mesh W} {b : Option M ↪ W}
  {q : W → XY}

theorem IndexSafe.mono (g : IndexSafe T a p) (h : Gains T a p U b q) : IndexSafe U b q := by
  rcases g with gap|sep
  · exact Or.inl gap
  exact Or.inr fun i j ne => (sep i j ne).trans_le (h.dist _ _)

theorem Uncapped.least [Fintype V] (w : Uncapped A T a p s l) (cond : IndexSafe T a p) :
    ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (U : Mesh W)
      (b : Option M ↪ W) (q : W → XY), Fintype.card W ≤ Fintype.card V ∧
      Uncapped A U b q s l ∧ Gains T a p U b q ∧ ¬ Reduced A U.faces (U.idx ∘ b) q s l := by
  let P := fun n : ℕ => ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (U : Mesh W)
    (b : Option M ↪ W) (q : W → XY), Fintype.card W = n ∧
    Uncapped A U b q s l ∧ Gains T a p U b q
  have self : P (Fintype.card V) := ⟨V,inferInstance,inferInstance,T,a,p,rfl,w,Gains.refl _ _ _⟩
  have some : ∃ n, P n := ⟨_,self⟩
  obtain ⟨W,dw,fw,U,b,q,eq,sel,up⟩ := Nat.find_spec some
  refine ⟨W,dw,fw,U,b,q,eq.trans_le (Nat.find_min' some self),sel,up,?_⟩
  intro red
  obtain ⟨X,dx,fx,K,c,r,lt,h,g⟩ := red.pack (cond.mono up)
  exact Nat.find_min some (lt.trans_eq eq) ⟨X,dx,fx,K,c,r,rfl,h,up.trans g⟩

theorem Uncapped.mark_bound (w : Uncapped A T a p s l) (i : Option M) : N (p (a i)) ≤ 1 := by
  have root : p (a none) = 0 := w.terminal none
  have belong (j) : (T.idx ∘ a) j ∈ stamp (T.idx ∘ a) := mem_image_of_mem _ (mem_univ j)
  have x := (T.polygon.label_chord (dev p) (T.idx (a i)) (T.idx (a none))).trans
    (((T.polygon.solid _).mark_dist _ (belong i) (belong none)).trans
      (w.data.cost_le (T.polygon.solid _)))
  change N (p (a i)-p (a none)) ≤ 1 at x
  rwa [root,sub_zero] at x

theorem Uncapped.box (w : Uncapped A T a p s l)
    (marked : ∀ q, Sector (vertices T.faces) (dev p) q → ∃ i, a i = q)
    (i : V) : N (p i) ≤ 1 := by
  obtain ⟨u,bound,eq⟩ := norming (p i)
  rw [←eq]
  by_cases zero : u=0
  · simp [zero,Oct.Lattice.dot]
  obtain ⟨q,_,sector,top⟩ := sector_max (dev p) ⟨i,T.full i⟩ zero
  obtain ⟨j,rfl⟩ := marked _ sector
  exact (top i (T.full i)).trans ((bound _).trans (w.mark_bound j))

theorem Uncapped.freeze (w : Uncapped A T a p s l)
    (marked : ∀ q, Sector (vertices T.faces) (dev p) q → ∃ i, a i = q) :
    ∃ Z, Frozen A T a p s l Z ∧ ∀ i, N (p i) ≤ 1 := by
  obtain ⟨Z,u⟩ := w.data.witness
  refine ⟨Z,⟨u.to_fixed,w.data.lo,w.data.hi,w.data.nonneg,w.data.one,w.valid,?_⟩,w.box marked⟩
  intro i
  exact (N_sq_bounds _).1.trans (by nlinarith [N_nonneg (p i),w.box marked i])

end Oct.Marked
