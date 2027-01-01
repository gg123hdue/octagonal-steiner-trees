import OctLatticeCapacity

/-!
The actual fan and real contact supports induce a checker mesh and its scaled loads.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

variable {ι : Type*} {E : ι → ι → Prop} {p : ι → ℝ × ℝ} {v : ι}

/-- Real cyclic incidence before passing to checker coordinates. No
injectivity of the planar development, or of keys beyond m, is needed. -/
structure Rim (c : Chart E p v) where
  m : ℕ
  key : ℕ → ι
  distinct : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → key i = key j → i = j
  star : ℕ → List ℕ
  middle : ℕ → List ℕ
  shape : ∀ i, 1 ≤ i → i ≤ m →
    star i = Bridge.nextAt m i :: (middle i ++ [Bridge.prevAt m i])
  edge : ∀ i, ∀ j ∈ star i, E (key i) (key j)
  triangle : ∀ i a b, Bridge.successive (star i) a b →
    E (key a) (key b) ∧
    0 < det (c.pos (key a)-c.pos (key i)) (c.pos (key b)-c.pos (key i))
  third : ∀ i j a b, i<j → Bridge.successive (star i) j a →
    Bridge.successive (star j) b i → a=b

namespace Rim
variable {c : Chart E p v} (R : Rim c) [DecidableEq ι] (P : Charges ι)

def point (i : ℕ) := c.pos (R.key i)

def mesh : Bridge.Mesh r where
  m := R.m
  base := 1
  label := fun i => c.label (R.key i)
  star := R.star
  w := P.scaled R.key
  symm := P.symmetric R.key
  pressure := P.cap R.key R.distinct
  spoke := fun i j h => c.adj (R.edge i j h)
  face := by
    intro i a b h
    obtain ⟨u,w,hr⟩ := h
    obtain ⟨he,hp⟩ := R.triangle i a b ⟨u,w,hr⟩
    exact ⟨c.adj he,c.wedge (R.edge i a (by rw [hr]; simp))
      (R.edge i b (by rw [hr]; simp)) hp⟩
  third := R.third

theorem sectors (hr : 4 ≤ c.run) (i : ℕ) :
    ∀ j ∈ (R.mesh P).star i,
      InSector (Disk.sect c.run ((R.mesh P).code i j)) (R.point j-R.point i) :=
  fun j hj => (c.heading (R.edge i j hj) hr).1

def term (g : ι → ι → ℝ × ℝ) (i j : ℕ) :=
  P.y (R.key i) (R.key j) • g (R.key i) (R.key j)

theorem pull {g : ι → ι → ℝ × ℝ} {i j : ℕ} (hr : 4 ≤ c.run) (hj : j ∈ R.star i)
    (hs : P.y (R.key i) (R.key j) ≠ 0 →
      Supports (R.point j-R.point i) (g (R.key i) (R.key j))) :
    ((R.mesh P).pull c.run i j).val = (40:ℝ) • R.term P g i j := by
  let d := Disk.sect c.run ((R.mesh P).code i j)
  change (40*P.y (R.key i) (R.key j)) • (Bridge.normal r d).val =
    (40:ℝ) • P.y (R.key i) (R.key j) • g (R.key i) (R.key j)
  rw [mul_smul]
  by_cases hy : P.y (R.key i) (R.key j) = 0
  · simp [hy]
  obtain ⟨he,hp⟩ := hs hy
  have hn : g (R.key i) (R.key j) = (Bridge.normVec r (Disk.heading d)).val :=
    (c.heading (R.edge i j hj) hr).2.2.2 _ hp he
  rw [hn,Bridge.normal_eq]

theorem pull_sum {g : ι → ι → ℝ × ℝ} {i : ℕ} (hr : 4 ≤ c.run)
    (hs : ∀ j ∈ R.star i, P.y (R.key i) (R.key j) ≠ 0 →
      Supports (R.point j-R.point i) (g (R.key i) (R.key j))) :
    ((R.mesh P).sum c.run i (R.star i)).val =
      (40:ℝ) • ((R.star i).map (R.term P g i)).sum := by
  suffices aux : ∀ xs : List ℕ, xs ⊆ R.star i →
      ((R.mesh P).sum c.run i xs).val = (40:ℝ) • (xs.map (R.term P g i)).sum by
    exact aux _ (by exact fun _ h => h)
  intro xs
  induction xs with
  | nil => simp [Bridge.Mesh.sum,Bridge.Pt.val,Bridge.origin]
  | cons j xs ih =>
    intro hh
    have mem := hh List.mem_cons_self
    rw [List.map_cons,List.sum_cons,smul_add,Bridge.Mesh.sum]
    exact congrArg₂ (·+·) (R.pull P hr mem (hs j mem)) (ih (fun _ h => hh (List.mem_cons_of_mem _ h)))

end Rim

end
end Oct.Lattice
