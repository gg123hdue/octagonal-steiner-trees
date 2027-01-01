import MarkedPaths
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Compactness of the space of endpoints and costs of bounded-length
itineraries, attainment, and continuity, without injectivity of the development.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace Oct.Marked

variable {X E F : Type*} [PseudoMetricSpace E]
variable {face : F → Set X} {dev : X → E} {x y : X}

/-- Paths with at most n steps. Storing both endpoints makes the recursive
operation an image of a compact set with a closed incidence condition. -/
def ledger (face : F → Set X) (dev : X → E) (n : ℕ) : Set (X × X × ℝ) :=
  { p | ∃ l : List F, l.length ≤ n ∧ Route face dev p.1 p.2.1 l p.2.2 }

def prepend (dev : X → E) (p : X × X × X × ℝ) : X × X × ℝ :=
  (p.1, p.2.2.1, dist (dev p.1) (dev p.2.1) + p.2.2.2)

theorem ledger_zero :
    ledger face dev 0 = (fun x : X => (x,x,(0:ℝ))) '' Set.univ := by
  ext ⟨x,y,c⟩
  constructor
  · rintro ⟨l,h,p⟩
    change Route face dev x y l c at p
    cases p with
    | nil => exact ⟨_,trivial,rfl⟩
    | step => simp at h
  · rintro ⟨t,_,eq⟩
    cases eq
    exact ⟨[],le_rfl,.nil _⟩

theorem ledger_succ (n : ℕ) :
    ledger face dev (n+1) = ledger face dev n ∪
      ⋃ i, prepend dev '' (face i ×ˢ
         (ledger face dev n ∩ {p : X × X × ℝ | p.1 ∈ face i})) := by
  ext ⟨x,y,c⟩
  constructor
  · rintro ⟨l,hl,p⟩
    change Route face dev x y l c at p
    cases p with
    | nil => exact Or.inl ⟨[],Nat.zero_le _,.nil _⟩
    | @step a b e k d i hx hb tail =>
      refine Or.inr (Set.mem_iUnion.mpr ⟨i, (x,b,y,d), ⟨hx, ⟨k, ?_,tail⟩,hb⟩,rfl⟩)
      simpa only [List.length_cons,Nat.succ_le_succ_iff] using hl
  · rintro (⟨a,ha,h⟩|h)
    · exact ⟨a,ha.trans (Nat.le_succ _),h⟩
    · obtain ⟨i,⟨a,b,e,d⟩,⟨ha,⟨l,hl,p⟩,hb⟩,eq⟩ := Set.mem_iUnion.mp h
      dsimp only [prepend] at eq
      cases eq
      exact ⟨i :: l, Nat.succ_le_succ hl, .step i ha hb p⟩

section Topological
variable [TopologicalSpace X] [Finite F]

theorem continuous_prepend (hd : Continuous dev) : Continuous (prepend dev) := by
  exact continuous_fst.prodMk (continuous_snd.snd.fst.prodMk
    (((hd.comp continuous_fst).dist (hd.comp continuous_snd.fst)).add continuous_snd.snd.snd))

theorem compact_ledger [CompactSpace X] (hc : ∀ i, IsClosed (face i))
    (hd : Continuous dev) (n : ℕ) : IsCompact (ledger face dev n) := by
  induction n with
  | zero =>
    rw [ledger_zero]
    exact isCompact_univ.image (continuous_id.prodMk (continuous_id.prodMk continuous_const))
  | succ n ih =>
    rw [ledger_succ]
    apply ih.union
    apply isCompact_iUnion
    intro i
    exact ((hc i).isCompact.prod (ih.inter_right ((hc i).preimage continuous_fst))).image
      (continuous_prepend hd)

/-- A shortest path exists, with no repeated face. Flat triangles and their
zero-distance identifications are included. -/
theorem Joined.attained [CompactSpace X] [T1Space X]
    (h : Joined face dev x y) (hc : ∀ i, IsClosed (face i)) (hd : Continuous dev) :
    ∃ l : List F, l.Nodup ∧ Route face dev x y l (intrinsic face dev x y) := by
  let _ := Fintype.ofFinite F
  let n := Fintype.card F
  let K := ledger face dev n ∩ {p : X × X × ℝ | p.1 = x ∧ p.2.1 = y}
  have ck : IsCompact K := by
    exact (compact_ledger hc hd n).inter_right
      ((isClosed_singleton.preimage continuous_fst).inter
        (isClosed_singleton.preimage continuous_snd.fst))
  have nk : K.Nonempty := by
    obtain ⟨l,c,p⟩ := h
    obtain ⟨a,w,q,nd,_⟩ := p.reduce
    exact ⟨(x,y,w), ⟨a,nd.length_le_card,q⟩,rfl,rfl⟩
  obtain ⟨⟨a,b,w⟩,⟨⟨l,_,p⟩,ea,eb⟩,best⟩ :=
    ck.exists_isMinOn nk (continuous_snd.snd.continuousOn)
  change a=x at ea
  change b=y at eb
  subst a b
  have hw : w ≤ intrinsic face dev x y := by
    apply h.lower
    intro k c q
    obtain ⟨d,s,u,nd,hs⟩ := q.reduce
    exact le_trans (best (a := (x,y,s)) ⟨⟨d,nd.length_le_card,u⟩,rfl,rfl⟩) hs
  obtain ⟨k,d,q,nd,hdw⟩ := p.reduce
  have eq : d = intrinsic face dev x y := le_antisymm (hdw.trans hw) q.bound
  exact ⟨k,nd,eq ▸ q⟩

/-- If a limiting representative can be changed at zero distance, there
is an actual finite itinerary implementing that change. -/
theorem zero_iff_route [CompactSpace X] [T1Space X]
    (h : Joined face dev x y) (hc : ∀ i, IsClosed (face i)) (hd : Continuous dev) :
    intrinsic face dev x y = 0 ↔ ∃ l, Route face dev x y l 0 := by
  constructor
  · intro he
    obtain ⟨l,_,p⟩ := h.attained hc hd
    exact ⟨l,he ▸ p⟩
  · rintro ⟨l,p⟩
    exact le_antisymm p.bound h.nonneg

/-- Near a point of a finite closed cover, every face containing the
varying point also contains the fixed one. -/
theorem local_chord (hc : ∀ i, IsClosed (face i)) (cover : ∀ x, ∃ i, x ∈ face i)
    (dev : X → E) (x : X) :
    ∀ᶠ z in 𝓝 x, intrinsic face dev x z = dist (dev x) (dev z) := by
  have h : ∀ᶠ z in 𝓝 x, ∀ i, z ∈ face i → x ∈ face i := by
    apply eventually_all.mpr
    intro i
    by_cases hx : x ∈ face i
    · exact Eventually.of_forall fun _ _ => hx
    · exact (show ∀ᶠ z in 𝓝 x, z ∈ (face i)ᶜ from
        (hc i).isOpen_compl.mem_nhds hx).mono fun _ hz h => (hz h).elim
  filter_upwards [h] with z hz
  obtain ⟨i,hi⟩ := cover z
  exact intrinsic_same_face i (hz i hi) hi

theorem continuous_intrinsic (hc : ∀ i, IsClosed (face i)) (cover : ∀ x, ∃ i, x ∈ face i)
    (hd : Continuous dev) (all : ∀ x y, Joined face dev x y) :
    Continuous (fun p : X × X => intrinsic face dev p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  let D := fun p : X × X => dist (dev x) (dev p.1) + dist (dev y) (dev p.2)
  have hD : Continuous D :=
    (continuous_const.dist (hd.comp continuous_fst)).add
      (continuous_const.dist (hd.comp continuous_snd))
  have hzero : D (x,y) = 0 := by simp [D]
  rw [Metric.continuousAt_iff']
  intro ε hε
  have small : ∀ᶠ p in 𝓝 (x,y), D p < ε :=
    hD.continuousAt.eventually (gt_mem_nhds (hzero ▸ hε))
  have h₁ := (continuous_fst.tendsto (x,y)).eventually (local_chord hc cover dev x)
  have h₂ := (continuous_snd.tendsto (x,y)).eventually (local_chord hc cover dev y)
  filter_upwards [small,h₁,h₂] with p hp hx hy
  rw [Real.dist_eq, abs_lt]
  change dist (dev x) (dev p.1) + dist (dev y) (dev p.2) < ε at hp
  rw [← hx, ← hy] at hp
  constructor
  · linarith [(all x p.1).triangle (all p.1 y),
      (all p.1 p.2).triangle (all p.2 y), (all y p.2).comm]
  · linarith [(all p.1 x).triangle (all x p.2),
      (all x y).triangle (all y p.2), (all x p.1).comm]

end Topological
end Oct.Marked
