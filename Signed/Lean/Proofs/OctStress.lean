import OctArms
import OctForest
/-! From local optimality of the developed positions to a single
system of balanced segment forces and nonnegative contact stresses.
Only lower bounds by straight displacements are used at contacts. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Pressure
open Oct.MST Finset Filter Topology
variable {I X H : Type*} [Fintype I] [Fintype H] [Fintype X]
  [DecidableEq I] [DecidableEq X]

def step (m : I → X) (p : X → Vec) (e : I × I) : Vec := p (m e.2) - p (m e.1)

/-- The moved disk may change with the velocity. Its intrinsic distances
must approach the old ones, dominate chords, and preserve local optimality. -/
def Local (A : Arms X H) (m : I → X) (p : X → Vec) (D : I → I → ℝ) (b : ℝ) : Prop :=
  ∀ v : X → Vec, ∃ d : ℝ → I → I → ℝ,
    (∀ i j, Tendsto (fun t => d t i j) (𝓝[>] 0) (𝓝 (D i j))) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∀ i j, d t i j = d t j i) ∧
      (∀ i j, Lattice.N (step m (p+t • v) (i,j)) ≤ d t i j) ∧
      b * price (d t) univ ≤ A.cost (p + t • v)

def base (D : I → I → ℝ) (e : I × I) : ℝ := (D e.1 e.2 + 1)/2

def activeCov (D : I → I → ℝ) (g : I × I → Vec) (e : I × I) :=
  if D e.1 e.2 = 1 then g e else 0

/-- Only the off-diagonal positions are used. The half-gap on noncontacts
allows a uniform estimate without a derivative at any noncontact. -/
structure Contact (m : I → X) (p : X → Vec) (D : I → I → ℝ)
    (g : I × I → Vec) : Prop where
  sep : ∀ i j, i ≠ j → 1 ≤ D i j
  tight : ∀ e : I × I, e.1 ≠ e.2 → D e.1 e.2 = 1 →
    Lattice.N (step m p e) = 1 ∧ Supports (step m p e) (g e)

def scatter (m : I → X) (g : I × I → Vec) (e : I × I) : X → Vec :=
  flow (m e.1) (m e.2) (g e)

variable {m : I → X} {p : X → Vec} {D : I → I → ℝ} {g : I × I → Vec}
  {b : ℝ} {A : Arms X H}
omit [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] in
theorem step_move (m : I → X) (p v : X → Vec) (e : I × I) (t : ℝ) :
    step m (p + t • v) e = step m p e + t • step m v e := by
  simp only [step,Pi.add_apply,Pi.smul_apply,smul_sub]
  abel

omit [DecidableEq I] in
theorem Contact.below (c : Contact m p D g) {d : ℝ → I → I → ℝ}
    (hd : ∀ i j, Tendsto (fun t => d t i j) (𝓝[>] 0) (𝓝 (D i j))) (v : X → Vec) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e : I × I, e.1 ≠ e.2 →
      Lattice.N (step m (p+t • v) e) ≤ d t e.1 e.2 →
      base D e + t * pair (scatter m (activeCov D g) e) v ≤ d t e.1 e.2 := by
  apply eventually_all.mpr
  intro e
  by_cases h : e.1 = e.2
  · exact Eventually.of_forall (fun _ ne => (ne h).elim)
  by_cases ht : D e.1 e.2 = 1
  · obtain ⟨hs,hg⟩ := c.tight _ h ht
    refine Eventually.of_forall fun t _ hch => le_trans ?_ hch
    apply le_trans _ (hg.2 _)
    rw [step_move,dot_add',dot_smul',hg.1,hs,scatter,pair_flow]
    simp [activeCov,base,ht,step]
  · have he : base D e < D e.1 e.2 := by
      unfold base
      linarith [lt_of_le_of_ne (c.sep _ _ h) (Ne.symm ht)]
    filter_upwards [(hd e.1 e.2).eventually (Ioi_mem_nhds he)] with t ht' _ _
    rw [scatter,pair_flow]
    simp only [activeCov, ht, ↓reduceIte, dot_zero, mul_zero, add_zero]
    exact le_of_lt ht'

abbrev Trees (I : Type*) [Fintype I] [DecidableEq I] :=
  {T : Finset (I × I) // Shape univ T}

def offset (D : I → I → ℝ) (b : ℝ) (T : Trees I) : ℝ := b * ∑ e ∈ T.val, base D e
def slope (m : I → X) (D : I → I → ℝ) (g : I × I → Vec) (b : ℝ)
    (T : Trees I) : X → Vec := b • ∑ e ∈ T.val, scatter m (activeCov D g) e
def aim (I : Type*) [Fintype I] (b : ℝ) : ℝ := b * ((Fintype.card I - 1 : ℕ) : ℝ)

omit [Fintype X] [DecidableEq X] in
theorem Contact.intercept (c : Contact m p D g) (hb : 0 ≤ b) (T : Trees I) :
    aim I b ≤ offset D b T := by
  apply mul_le_mul_of_nonneg_left _ hb
  calc
    _ = ∑ _ ∈ T.val, (1 : ℝ) := by simp [T.property.count]
    _ ≤ _ := by
      apply sum_le_sum
      intro e he
      unfold base
      linarith [c.sep _ _ (T.property.ends e he).2.2]


omit [Fintype X] [DecidableEq X] in
theorem Contact.only_tight (c : Contact m p D g) (hb : 0 < b) (T : Trees I)
    (ht : offset D b T = aim I b) {e : I × I} (he : e ∈ T.val) :
    D e.1 e.2 = 1 := by
  by_contra hn
  have h₁ : ∀ e ∈ T.val, 1 ≤ D e.1 e.2 :=
    fun i hi => c.sep _ _ (T.property.ends i hi).2.2
  have he' := lt_of_le_of_ne (h₁ e he) (Ne.symm hn)
  apply ht.symm.not_lt
  apply mul_lt_mul_of_pos_left _ hb
  calc
    _ = ∑ _ ∈ T.val, (1 : ℝ) := by simp [T.property.count]
    _ < _ := sum_lt_sum
      (fun i hi => by unfold base; linarith [h₁ i hi]) ⟨e,he,by unfold base; linarith⟩

theorem Local.chosen (local_min : Local A m p D b) (c : Contact m p D g) (hb : 0 ≤ b)
    (v : X → Vec) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ a T, offset D b T + t * pair (slope m D g b T) v ≤
      pair (A.choice a) p + t * pair (A.choice a) v := by
  obtain ⟨d,hd,hg⟩ := local_min v
  filter_upwards [hg, c.below hd v] with t ht h
  obtain ⟨hs,hch,hcmp⟩ := ht
  obtain ⟨a,ha⟩ := A.attain (p+t • v)
  have hdnn : ∀ i j, 0 ≤ d t i j := fun i j => (Lattice.N_nonneg _).trans (hch i j)
  obtain ⟨U,hU,eu⟩ := (prim_attains hdnn hs).shape
  refine ⟨a,⟨U,hU⟩, ?_⟩
  rw [← pair_move,ha]
  apply le_trans _ hcmp
  change _ ≤ b * mass (bottle (d t)) univ
  rw [← eu]
  have hsum : (∑ e ∈ U, (base D e + t * pair (scatter m (activeCov D g) e) v))
      ≤ weight (d t) U := sum_le_sum
      fun e he => h e (hU.ends _ he).2.2 (hch e.1 e.2)
  rw [sum_add_distrib,← mul_sum] at hsum
  rw [offset,slope,pair_smul,pair_sum]
  change b * (∑ e ∈ U, base D e) + t * (b * ∑ e ∈ U, pair (scatter m (activeCov D g) e) v) ≤ _
  convert mul_le_mul_of_nonneg_left hsum hb using 1
  ring


open scoped Classical in
/-- A pressure certificate includes all mixture coefficients, supported on
actual spanning trees of the unit contacts. -/
theorem Local.balance (local_min : Local A m p D b) (c : Contact m p D g)
    (hb : 0 < b) (hcost : A.cost p = aim I b) :
    ∃ (f : H → Vec) (z : I × I → ℝ),
      (∀ i, Supports (A.diff p i) (f i)) ∧
      (∀ e, 0 ≤ z e) ∧
      (∀ e : I × I, z e ≠ 0 → e.1 ≠ e.2 ∧ D e.1 e.2 = 1) ∧
      (∀ U : Finset I, (∑ e ∈ U ×ˢ U, z e) ≤ b * ((U.card - 1 : ℕ) : ℝ)) ∧
      A.loads f = ∑ e, z e • scatter m g e ∧
      ∃ w : {T : Trees I // offset D b T = aim I b} → ℝ,
        Mixture w ∧ z = rate (fun j => j.val.val) w b := by
  classical
  let left (a : H → Face) := pair (A.choice a) p
  let K := {a : H → Face // left a = aim I b}
  let J := {T : Trees I // offset D b T = aim I b}
  have ha : ∀ a, left a ≤ aim I b := fun a => (A.choice_le p a).trans_eq hcost
  have variation' := variation A.choice (slope m D g b) left (offset D b) (aim I b)
    ha (c.intercept hb.le) (local_min.chosen c hb.le)
  obtain ⟨u,w,hu,hw,he⟩ := common_pressure
    (fun a : K => A.choice a.val) (fun j : J => slope m D g b j.val) variation'
  obtain ⟨f,hf,hwe⟩ := A.average p (fun a : K => a.val)
    (fun a => a.property.trans hcost.symm) hu
  let T (j : J) := j.val.val
  let z := rate T w b
  have member (e : I × I) (hne : z e ≠ 0) : e.1 ≠ e.2 ∧ D e.1 e.2 = 1 := by
    have hex : ∃ j, e ∈ T j := by
      by_contra! hn
      exact hne (rate_zero _ _ hn)
    obtain ⟨j,hj⟩ := hex
    exact ⟨(j.val.property.ends e hj).2.2, c.only_tight hb j.val j.property hj⟩
  refine ⟨f,z,hf,rate_nn T hw hb.le,member,
    rate_cap (fun j : J => j.val.property) hw hb.le, ?_, w,hw,rfl⟩
  rw [hwe,he]
  apply Eq.trans (rate_load T w b (scatter m (activeCov D g))).symm
  refine sum_congr rfl fun e _ => ?_
  by_cases hz : z e = 0
  · change z e • _ = z e • _
    rw [hz,zero_smul,zero_smul]
  · simp [scatter,activeCov,(member e hz).2,z]

end Oct.Pressure
