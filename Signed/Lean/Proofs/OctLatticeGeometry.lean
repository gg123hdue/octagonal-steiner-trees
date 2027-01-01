import OctLatticeMesh

/-!
Geometry of the checker derived from physical rays, triangulation and equilibrium.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

variable {ι : Type*} {E : ι → ι → Prop} {p : ι → ℝ × ℝ} {v : ι}
    {c : Chart E p v} {t : ℝ}

theorem Chart.params (c : Chart E p v) (ht : q^2 ≤ t ∧ t ≤ q) :
    Bridge.Parameters r c.s t c.run := by
  refine ⟨by linarith [r_sq],by linarith [r_lo],c.run_lt,?_,?_⟩
  · split
    next h => exact c.mode.mp h
    next h => exact ⟨lt_of_le_of_ne c.bounds.1 (fun e => h (c.mode.mpr e.symm)),c.bounds.2⟩
  · exact ⟨by linarith [q_sq,one_add_q],ht.2⟩

namespace Rim
variable (R : Rim c)

/-- A leaf selects an occurrence in a fan by a real displacement in the
closed cone of two successive sides. No winding number is supplied. -/
structure Routes where
  ray : ℕ → ℝ × ℝ
  sign : ℕ → Bool
  colour : ℕ → Fin 3
  pre : ℕ → List ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  post : ℕ → List ℕ
  hit : ∀ i, 1 ≤ i → i ≤ R.m → R.star i = pre i ++ a i :: b i :: post i
  cone : ∀ i, 1 ≤ i → i ≤ R.m →
    Between (R.point (a i)-R.point i) (ray i) (R.point (b i)-R.point i)
  shape : ∀ i, 1 ≤ i → i ≤ R.m →
    ∃ l : ℝ, 0 < l ∧ ray i = l • signed (sign i) (pureRay (colour i))

variable [DecidableEq ι] (P : Charges ι) (T : Routes R)

def Routes.dir {R : Rim c} (T : Routes R) (i : ℕ) := direction (T.sign i) (T.colour i)

def front (i : ℕ) :=
  offset (R.mesh P) i c.run (Bridge.nextAt R.m i) (T.a i) (T.dir i) (T.pre i).length

/-- Besides both checker inequalities this states exactly where the
lifted offset lies, measured from the beginning of the chosen face. -/
theorem locate (hr : 4 ≤ c.run) (i : ℕ) (h : 1 ≤ i) (e : i ≤ R.m) :
    let f := R.front P T i
    let M := R.mesh P
    let j := M.code i (Bridge.nextAt R.m i)
    (f + Disk.sect c.run j + 1)%8 = T.dir i ∧
    f < Bridge.sweep j ((R.middle i).length+1) ∧
    Bridge.sweep j (T.pre i).length ≤ f ∧
    f < Bridge.sweep j (T.pre i).length + Bridge.width (M.code i (T.a i)) := by
  obtain ⟨l,hl,he⟩ := T.shape i h e
  rw [← compass_pure] at he
  have hz := lifted_ray (M:=R.mesh P) (i:=i) (R.shape i h e) (T.hit i h e)
    (T.cone i h e) (direction_lt _ _) hl he (R.sectors P hr i)
  rw [List.length_append,List.length_singleton] at hz
  exact hz

/-- Physical pressure identity at each marked leaf using unscaled,
undirected charges. Zero-weight edges require no chosen subgradient. -/
structure Loads (g : ι → ι → ℝ × ℝ) (t : ℝ) : Prop where
  supports : ∀ i, 1 ≤ i → i ≤ R.m → ∀ j ∈ R.star i, P.y (R.key i) (R.key j) ≠ 0 →
    Supports (R.point j-R.point i) (g (R.key i) (R.key j))
  equal : ∀ i, 1 ≤ i → i ≤ R.m →
    ((R.star i).map (R.term P g i)).sum = signed (T.sign i) (force t (T.colour i))

def geometry {g : ι → ι → ℝ × ℝ} (hr : 4 ≤ c.run) (h : R.Loads P T g t) :
    Bridge.Geometry r t c.run where
  M := R.mesh P
  dir := T.dir
  front := R.front P T
  middle := R.middle
  shape := R.shape
  directions := fun i _ _ => direction_mem _ _
  ray := fun i lo hi => (R.locate P T hr i lo hi).1
  inside := fun i lo hi => (R.locate P T hr i lo hi).2.1
  balance := by
    intro i lo hi
    have he := R.pull_sum P hr (h.supports i lo hi)
    rw [h.equal i lo hi,← force_direction] at he
    exact Bridge.Pt.eq (congrArg Prod.fst he) (congrArg Prod.snd he)

end Rim

end
end Oct.Lattice
