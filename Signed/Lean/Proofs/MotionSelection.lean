import MotionIntermediate

/-! Every selected straight geodesic in the original mesh is convex
inside each panel if it uses an existing single-panel chord whenever
one is available. The proof uses coalescence only from nonlabels. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Oct.MST
namespace Oct.Motion
namespace Surface.Trace
variable {X V : Type} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
  {s : Surface X V n} {C : Set X} {a b x y z : X} {i j : V}
  (h : s.Trace a b C) (pos : 0 < s.d a b) (line : s.Straight a b)

include h pos line in
omit [CompactSpace X] in
theorem straight (hx : x ∈ C) (hy : y ∈ C) : s.Straight x y :=
  (s.chord_value pos line (h.onLine _ hx) (h.onLine _ hy)).trans (h.along _ hx _ hy).symm

include h pos line in
omit [CompactSpace X] in
theorem free_start (clear : s.Clear a b) (hx : x ∈ C) (hy : y ∈ C)
    (inner : s.Interior x) (hz : s.On x y z) (ne : z ≠ y) : s.Interior z := by
  intro k eq
  have m := s.aligned_path pos line (h.onLine _ hx) (h.onLine _ hy)
    (h.straight pos line hx hy) hz
  have e : s.d x y = |s.d a x - s.d a y| := h.along x hx y hy
  obtain le|le := le_total (s.d a x) (s.d a y)
  all_goals
    first | rw [abs_of_nonpos (sub_nonpos.mpr le)] at e
          | rw [abs_of_nonneg (sub_nonneg.mpr le)] at e
    rcases clear k (eq ▸ m) with u|u
    · have t := eq.trans u
      have f := s.pos (fun r : x = a => inner k (r.trans u.symm))
      have g := s.pos (fun r : a = y => ne (t.trans r))
      unfold On at hz
      rw [t, s.sym x a] at hz
      rw [s.sym x a] at f
      linarith
    · have t := eq.trans u
      have f := s.pos (fun r : x = b => inner k (r.trans u.symm))
      have g := s.pos (fun r : b = y => ne (t.trans r))
      have kx := h.onLine x hx
      have ky := h.onLine y hy
      unfold On at hz kx ky
      rw [t,s.sym b y] at hz
      rw [s.sym b y] at g
      linarith

include h pos line in
theorem recover (clear : s.Clear a b) (hx : x ∈ C) (inner : s.Interior x)
    (hz : s.On a b z) (face : s.Straight x z) : z ∈ C := by
  obtain ⟨y,hy,eq⟩ := h.onto (s.d a z) (s.nonneg _ _)
    (by unfold On at hz; linarith [s.nonneg z b])
  have dev := s.coordinate pos line (h.onLine _ hy)
  rw [eq,← s.coordinate pos line hz] at dev
  have e : y = z := s.coalesce (h.straight pos line hx hy) face
    (sub_left_inj.mp dev) (fun _ good ne => h.free_start pos line clear hx hy inner good ne)
  exact e ▸ hy

end Surface.Trace

namespace Mesh

variable {V : Type} [DecidableEq V] [Fintype V] (T : Mesh V)
  (n : ℕ) (p : V → XY) (hp : Positive T.faces (placement p))
  {a b : V} (ne : a ≠ b) (active : bottle (T.delta n p) a b = T.delta n p a b)

include ne active in
theorem choose_trace :
    ∃ C, (T.surface n p hp).Trace (T.atLabel a) (T.atLabel b) C ∧
      ∀ x, T.supported x a b → x ∈ C := by
  let s := T.surface n p hp
  let S := {x | T.supported x a b}
  have l : T.atLabel a ∈ S := by
    intro k ha _
    change dirac a k = 0
    simp [dirac,ha]
  have r : T.atLabel b ∈ S := by
    intro k _ hb
    change dirac b k = 0
    simp [dirac,hb]
  have pos := s.pos (T.at_inj.ne ne)
  have line := s.straight_of_clear (s.inj.ne ne) (s.clear_if_active active)
  have onLine (x : T.Pt) (h : x ∈ S) : s.On (T.atLabel a) (T.atLabel b) x :=
    edge_convex (T.between_convex n p hp ne active)
      (by change s.On (s.label a) (s.label b) (s.label a);unfold Surface.On;rw [s.diag,zero_add])
      (by change s.On (s.label a) (s.label b) (s.label b);unfold Surface.On;rw [s.diag,add_zero])
      ne h
  have along (x : T.Pt) (hx : x ∈ S) (y : T.Pt) (hy : y ∈ S) : s.Compatible (T.atLabel a) x y := by
    by_cases edge : T.shares a b
    · obtain ⟨f,u,v⟩ := edge
      exact (T.on_panel n p (supported_panel hx u v) (supported_panel hy u v)).trans
        (s.chord_value pos line (onLine _ hx) (onLine _ hy))
    have ends (z : T.Pt) (hz : z ∈ S) : z = T.atLabel a ∨ z = T.atLabel b := by
      by_contra! k
      obtain ⟨u,v⟩ := nonzero_ends hz k.1 k.2
      obtain ⟨f,hf⟩ := panel_cover z
      exact edge ⟨f,T.pos_mem hf u,T.pos_mem hf v⟩
    rcases ends _ hx with rfl|rfl <;> rcases ends _ hy with rfl|rfl
    · exact s.compat_refl _ _
    · simp [Surface.Compatible,s.diag,abs_of_nonneg (s.nonneg _ _)]
    · simp [Surface.Compatible,s.diag,s.sym (T.atLabel b) (T.atLabel a),abs_of_nonneg (s.nonneg _ _)]
    · exact s.compat_refl _ _
  obtain ⟨C,sub,h⟩ := s.trace_exists l r onLine along
  exact ⟨C,h,fun _ e => sub e⟩

include ne active in
omit [Fintype V] in
theorem trace_convex {C : Set T.Pt}
    (h : (T.surface n p hp).Trace (T.atLabel a) (T.atLabel b) C)
    (sub : ∀ x, T.supported x a b → x ∈ C) : T.PanelConvex (· ∈ C) := by
  let s := T.surface n p hp
  intro f x y z xf yf zf hx hy t ht hu e
  have clear := s.clear_if_active active
  have pos := s.pos (s.inj.ne ne)
  have line := s.straight_of_clear (s.inj.ne ne) clear
  have m := T.between_convex n p hp ne active f x y z xf yf zf
    (h.onLine _ hx) (h.onLine _ hy) t ht hu e
  by_cases ix : s.Interior x
  · exact h.recover pos line clear hx ix m (T.on_panel n p xf zf).symm
  by_cases iy : s.Interior y
  · exact h.recover pos line clear hy iy m (T.on_panel n p yf zf).symm
  have off (w : T.Pt) (hw : w ∈ C) (out : ¬s.Interior w) : T.supported w a b := by
    obtain ⟨i,hi⟩ := not_forall.mp out
    have eq := not_not.mp hi
    intro k ka kb
    rcases clear i (eq ▸ h.onLine _ hw) with u|u
    · rw [eq.trans u]
      change dirac a k = 0
      simp [dirac,ka]
    · rw [eq.trans u]
      change dirac b k = 0
      simp [dirac,kb]
  apply sub
  intro k ka kb
  simp [e,mix,off _ hx ix k ka kb,off _ hy iy k ka kb]

end Mesh
end Oct.Motion
