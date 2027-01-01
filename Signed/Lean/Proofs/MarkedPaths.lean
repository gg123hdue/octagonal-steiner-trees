import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
Finite face paths. The point type is the abstract realization, before
metric identification. A step needs two points on the same abstract face.
Equalities of coordinates do not supply extra steps.
-/

set_option autoImplicit false
noncomputable section
namespace Oct.Marked

variable {X E F : Type*} [PseudoMetricSpace E]

/-- A certificate of the cost of a finite path with an ordered face list. -/
inductive Route (face : F → Set X) (dev : X → E) :
    X → X → List F → ℝ → Prop
  | nil (x : X) : Route face dev x x [] 0
  | step {x z y : X} {l : List F} {c : ℝ} (i : F)
      (hx : x ∈ face i) (hz : z ∈ face i) (tail : Route face dev z y l c) :
      Route face dev x y (i :: l) (dist (dev x) (dev z) + c)

/-- Nonempty route relation, permitting a zero-step route. -/
def Joined (face : F → Set X) (dev : X → E) (x y : X) : Prop :=
  ∃ l c, Route face dev x y l c

/-- All costs are computed before the quotient. Statements using the
infimum for comparison require the indicated points to be joined. -/
def costs (face : F → Set X) (dev : X → E) (x y : X) : Set ℝ :=
  { c | ∃ l, Route face dev x y l c }

def intrinsic (face : F → Set X) (dev : X → E) (x y : X) : ℝ :=
  sInf (costs face dev x y)

variable {face : F → Set X} {dev : X → E}
variable {x y z : X} {l k : List F} {c d : ℝ}

theorem Route.joined (h : Route face dev x y l c) : Joined face dev x y :=
  ⟨l,c,h⟩

theorem Route.one (i : F) (hx : x ∈ face i) (hy : y ∈ face i) :
    Route face dev x y [i] (dist (dev x) (dev y)) := by
  simpa using (Route.step i hx hy (Route.nil (face := face) (dev := dev) y))

theorem Route.append (h : Route face dev x y l c) (g : Route face dev y z k d) :
    Route face dev x z (l ++ k) (c + d) := by
  induction h with
  | nil => simpa using g
  | step i hx hy _ ih =>
    simpa only [List.cons_append, add_assoc] using (Route.step i hx hy (ih g))

theorem Route.reverse (h : Route face dev x y l c) :
    Route face dev y x l.reverse c := by
  induction h with
  | nil => exact Route.nil _
  | @step x z y l c i hx hz _ ih =>
    have a := ih.append (Route.one i hz hx)
    simpa only [List.reverse_cons, dist_comm (dev z) (dev x), add_comm c] using a

theorem Route.chord (h : Route face dev x y l c) : dist (dev x) (dev y) ≤ c := by
  induction h with
  | nil => simp
  | @step x z y _ _ _ _ _ _ ih =>
    exact (dist_triangle (dev x) (dev z) (dev y)).trans (add_le_add le_rfl ih)

theorem Route.nonneg (h : Route face dev x y l c) : 0 ≤ c :=
  dist_nonneg.trans h.chord

/-- Enter directly from q into a specified later face of a simple itinerary,
deleting its prefix. No choice of a minimizing path is needed. -/
theorem Route.shortcut (h : Route face dev x y l c) (nd : l.Nodup)
    {i : F} (hi : i ∈ l) {q : X} (hq : q ∈ face i) :
    ∃ a w, Route face dev q y a w ∧ a.Nodup ∧ w ≤ dist (dev q) (dev x) + c := by
  induction h with
  | nil => simp at hi
  | @step x z y l c j hx hz tail ih =>
    rcases List.mem_cons.mp hi with h | h
    · subst j
      refine ⟨i :: l, _, Route.step i hq hz tail, nd, ?_⟩
      linarith [dist_triangle (dev q) (dev x) (dev z)]
    · obtain ⟨k,w,hk,nk,hw⟩ := ih (List.nodup_cons.mp nd).2 h
      exact ⟨k,w,hk,nk,by linarith [dist_triangle (dev q) (dev x) (dev z)]⟩

/-- The same face is never needed twice. This works also on flat faces. -/
theorem Route.reduce (h : Route face dev x y l c) :
    ∃ a w, Route face dev x y a w ∧ a.Nodup ∧ w ≤ c := by
  induction h with
  | nil => exact ⟨[],0,.nil _,List.nodup_nil,le_rfl⟩
  | @step x z y l c i hx hz tail ih =>
    obtain ⟨a,w,g,nd,hw⟩ := ih
    by_cases hi : i ∈ a
    · obtain ⟨b,t,f,nb,ht⟩ := g.shortcut nd hi hx
      exact ⟨b,t,f,nb,ht.trans (add_le_add le_rfl hw)⟩
    · exact ⟨i :: a,_,.step i hx hz g,List.nodup_cons.mpr ⟨hi,nd⟩,
             add_le_add le_rfl hw⟩

theorem Joined.refl (face : F → Set X) (dev : X → E) (x : X) : Joined face dev x x :=
  (Route.nil x).joined

theorem Joined.symm (h : Joined face dev x y) : Joined face dev y x := by
  obtain ⟨l,c,p⟩ := h
  exact p.reverse.joined

theorem Joined.trans (h : Joined face dev x y) (g : Joined face dev y z) :
    Joined face dev x z := by
  obtain ⟨l,c,p⟩ := h
  obtain ⟨k,d,q⟩ := g
  exact (p.append q).joined

theorem costs_bdd (face : F → Set X) (dev : X → E) (x y : X) :
    BddBelow (costs face dev x y) := by
  refine ⟨0, ?_⟩
  rintro c ⟨l,h⟩
  exact h.nonneg

theorem Route.bound (h : Route face dev x y l c) : intrinsic face dev x y ≤ c :=
  csInf_le (costs_bdd face dev x y) ⟨l,h⟩

theorem Joined.lower (h : Joined face dev x y)
    (g : ∀ {l c}, Route face dev x y l c → d ≤ c) :
    d ≤ intrinsic face dev x y := by
  obtain ⟨l,c,p⟩ := h
  apply le_csInf (s := costs face dev x y) ⟨c,l,p⟩
  rintro w ⟨a,f⟩
  exact g f

theorem Joined.chord (h : Joined face dev x y) : dist (dev x) (dev y) ≤ intrinsic face dev x y :=
  h.lower fun g => g.chord

theorem Joined.nonneg (h : Joined face dev x y) : 0 ≤ intrinsic face dev x y :=
  dist_nonneg.trans h.chord

theorem intrinsic_same_face (i : F) (hx : x ∈ face i) (hy : y ∈ face i) :
    intrinsic face dev x y = dist (dev x) (dev y) := by
  have g := Route.one (dev := dev) i hx hy
  exact le_antisymm g.bound g.joined.chord

@[simp] theorem intrinsic_self (face : F → Set X) (dev : X → E) (x : X) :
    intrinsic face dev x x = 0 :=
  le_antisymm (Route.nil x).bound (Joined.refl face dev x).nonneg

theorem Joined.comm (h : Joined face dev x y) : intrinsic face dev x y = intrinsic face dev y x :=
  le_antisymm (h.symm.lower fun p => p.reverse.bound) (h.lower fun p => p.reverse.bound)

theorem Joined.triangle (h : Joined face dev x y) (g : Joined face dev y z) :
    intrinsic face dev x z ≤ intrinsic face dev x y + intrinsic face dev y z := by
  apply sub_le_iff_le_add.mp
  apply h.lower
  intro l c p
  rw [sub_le_iff_le_add, add_comm c]
  apply sub_le_iff_le_add.mp
  apply g.lower
  intro k d q
  rw [sub_le_iff_le_add, add_comm d]
  exact (p.append q).bound

theorem Joined.changeDev (h : Joined face dev x y) {D : Type*} [PseudoMetricSpace D]
    (g : X → D) : Joined face g x y := by
  obtain ⟨l,c,p⟩ := h
  induction p with
  | nil => exact .refl _ _ _
  | step i hx hz _ ih => exact (Route.one i hx hz).joined.trans ih

theorem Route.perturb (h : Route face dev x y l c) (g : X → E) {ε : ℝ}
    (he : ∀ x, dist (dev x) (g x) ≤ ε) :
    ∃ w, Route face g x y l w ∧ w ≤ c + 2 * l.length * ε := by
  induction h with
  | nil => exact ⟨0,.nil _,by simp⟩
  | @step x z y a b i hx hz _ ih =>
    obtain ⟨w,p,hw⟩ := ih
    have hz' : dist (g z) (dev z) ≤ ε := by rw [dist_comm]; exact he z
    have ht : dist (g x) (dev x) ≤ ε := by rw [dist_comm]; exact he x
    refine ⟨_,.step i hx hz p,?_⟩
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [dist_triangle (g x) (dev x) (g z), dist_triangle (dev x) (dev z) (g z), he z]

theorem Joined.perturb_le [Fintype F] (h : Joined face dev x y) (g : X → E) {ε : ℝ}
    (he : ∀ x, dist (dev x) (g x) ≤ ε) :
    intrinsic face g x y ≤ intrinsic face dev x y + 2 * Fintype.card F * ε := by
  have ep : 0 ≤ ε := dist_nonneg.trans (he x)
  apply sub_le_iff_le_add.mp
  apply h.lower
  intro l c p
  obtain ⟨a,w,r,nd,hw⟩ := p.reduce
  obtain ⟨t,s,ht⟩ := r.perturb g he
  have hlen : (a.length : ℝ) ≤ Fintype.card F := by exact_mod_cast nd.length_le_card
  have hm := mul_le_mul_of_nonneg_right hlen ep
  linarith [s.bound]

theorem Joined.perturb [Fintype F] (h : Joined face dev x y) (g : X → E) {ε : ℝ}
    (he : ∀ x, dist (dev x) (g x) ≤ ε) :
    |intrinsic face g x y - intrinsic face dev x y| ≤ 2 * Fintype.card F * ε := by
  have h₁ := h.perturb_le g he
  have h₂ := (h.changeDev g).perturb_le dev (ε := ε) fun x => by
    rw [dist_comm]
    exact he x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Oct.Marked
