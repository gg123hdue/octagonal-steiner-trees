import BridgeGuardTest
import BridgeFixedCompletion
import BridgeGuardRadial
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Oct.Bridge.Rooted.Guarded
open Oct.Lattice Oct.Motion Oct.Marked Oct.Smooth
open Oct.Lattice.Wind (Along)
open scoped Classical

variable {M J V : Type} [DecidableEq V] [Fintype V]
  {T : Topology M J} {τ : Colour ≃ Colour} {A : Motion.Mesh V} {a : Option M ↪ V}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m : Option M} {u v w : Limb M J}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}
  {d : A.Cycle} {γ : M ⊕ J → ℝ → A.Pt}


variable {δ σ : ℝ → A.Pt} {X Y : A.Pt} {b : ℝ}
variable [Fintype M] [Fintype J] {s : FixedState M J A}

theorem arm_diff (h : Fixed T A a p t l g) (r : Track T τ (joint j) u) :
    A.coords p (g u.root) - A.coords p (g (joint j)) = l u.key • bearing T t j u := by
  rw [(h.directed r.link.rev).1,← track_ray r,smul_smul,mul_comm]

theorem radial_splay (k : Darts T A s.1 s.2.2 γ)
    (h : Fixed T A a s.1 s.2.1.2 s.2.1.1 s.2.2) (r : Track T τ (joint j) u)
    (ball : AvoidBall T A s (joint j) u b)
    (edge : A.StraightEdge s.1 (s.2.2 (joint j)) Y δ)
    (ne : Lattice.det (bearing T s.2.1.2 j u)
      (A.coords s.1 Y - A.coords s.1 (s.2.2 (joint j))) ≠ 0)
    (near : A.oct s.1 (s.2.2 (joint j)) Y ≤ b) :
    Splay (s.2.2 (joint j)) (Branch γ u) (δ '' Set.Icc 0 1) := by
  intro z branch cut
  obtain ⟨t,ht,rfl⟩ := cut
  obtain ⟨e,he,q,hq,eq⟩ := branch
  have D : Strand A s.1 (s.2.2 (joint j)) Y δ := ⟨edge.start,edge.finish,edge.cont,edge.line⟩
  rcases List.mem_cons.mp he with rfl|tail
  · have line := (k u.key).line q hq
    rw [eq] at line
    have eq₁ := strand_diff D ht
    have eq₂ := arm_diff h r
    have align : ∃ c : ℝ, A.coords s.1 (δ t) - A.coords s.1 (s.2.2 (joint j)) =
        c • bearing T s.2.1.2 j u := by
      rcases r.link.rev with ⟨a,b⟩|⟨a,b⟩
      · rw [←a,←b] at line
        exact ⟨(1-q)*s.2.1.1 u.key,by rw [line,←smul_smul,←eq₂,mix];module⟩
      rw [←a,←b] at line
      exact ⟨q*s.2.1.1 u.key,by rw [line,←smul_smul,←eq₂,mix];module⟩
    obtain ⟨c,ec⟩ := align
    have vanish := stationary_fork ne ec.symm eq₁.symm
    have nz : A.coords s.1 Y - A.coords s.1 (s.2.2 (joint j)) ≠ 0 := by
      intro eq
      exact ne (by rw [eq];simp [Lattice.det])
    rw [eq₁] at vanish
    rw [(smul_eq_zero.mp vanish).resolve_right nz,edge.start]
  have far := ball _ tail (δ t) (by
    rw [← eq]
    have S : Strand A s.1 (s.2.2 (T.parent e)) (s.2.2 (some e)) (γ e) :=
      ⟨(k e).start,(k e).finish,(k e).cont,(k e).line⟩
    unfold Rods.segment
    rw [S.left hq,S.right hq]
    exact le_of_eq (by ring))
  rw [D.left ht] at far
  exact (far.not_ge ((mul_le_of_le_one_left (A.polygon.joined _ _ _).nonneg ht.2).trans near)).elim

theorem smooth_part (h : Strand A p X Y δ) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    A.rho 0 p X (δ b) + A.rho 0 p (δ b) Y = A.rho 0 p X Y := by
  have L := h.sub (a:=0) ⟨le_rfl,zero_le_one⟩ hb
  have R := h.sub (b:=1) hb ⟨zero_le_one,le_rfl⟩
  rw [h.start] at L
  rw [h.finish] at R
  rw [strand_cost L,strand_cost R,strand_cost h,strand_diff h hb,
    show A.coords p Y - A.coords p (δ b) = (1-b) • (A.coords p Y - A.coords p X) by
      rw [h.line _ hb,mix];module,
    G_smul,G_smul,abs_of_nonneg hb.1,abs_of_nonneg (sub_nonneg.mpr hb.2)]
  ring

theorem first_tip (k : Darts T A p g γ) (h : Frozen T A a p t l g)
    (r : Track T τ (joint j) u) (pos : 0 < b) (small : b < l u.key) :
    ∃ X δ, A.StraightEdge p (g (joint j)) X δ ∧
      A.coords p X - A.coords p (g (joint j)) = b • bearing T t j u ∧
      A.rho 0 p (g (joint j)) X + A.rho 0 p X (g u.root) = A.rho 0 p (g (joint j)) (g u.root) ∧
      A.oct p (g (joint j)) X = b := by
  obtain ⟨δ,edge,_⟩ := guided k r.link.rev
  have line : Strand A p (g (joint j)) (g u.root) δ := ⟨edge.start,edge.finish,edge.cont,edge.line⟩
  have full := pos.trans small
  have ok : b/l u.key ∈ Set.Ioc (0:ℝ) 1 := ⟨div_pos pos full,(div_le_one full).mpr small.le⟩
  have ok' : b/l u.key ∈ Set.Icc (0:ℝ) 1 := ⟨ok.1.le,ok.2⟩
  refine ⟨_,_,initial_reg edge ok,?_,smooth_part line ok',?_⟩
  · rw [strand_diff line ok',arm_diff h.toFixed r,smul_smul,div_mul_cancel₀ _ full.ne']
  rw [line.left ok',h.jump r.link.rev,div_mul_cancel₀ _ full.ne']

theorem real_patch (s : FixedState M J A) (ok : s ∈ diagrams T A a)
    (c : A.Cycle) (z : Glued T τ (.fork e j u v) w) (out : m ∈ w.marks)
    (pos : 0 < b) (left : b < s.2.1.1 u.key) (right : b < s.2.1.1 v.key)
    (away : AvoidBall T A s (joint j) u b ∧ AvoidBall T A s (joint j) v b)
    (gap : ∀ i, Guard.Test (Arbor.endsAt a) c.r (a m) i →
      b < A.oct s.1 (s.2.2 (joint j)) (A.atLabel i)) :
    ∃ P : SectorPatch T A s.1 s.2.1.2 s.2.1.1 s.2.2 j u v, P.eps = b := by
  obtain ⟨h,live,γ,emb,k⟩ := ok
  have k : Darts T A s.1 s.2.2 γ := k
  obtain ⟨X,δ,L,px,ax,bx⟩ := first_tip k h z.shift_left.left pos left
  obtain ⟨Y,σ,R,py,ay,by'⟩ := first_tip k h z.shift_right.left pos right
  have ne : Lattice.det (bearing T s.2.1.2 j u) (bearing T s.2.1.2 j v) ≠ 0 := by
    rcases fork_turns z h.lo h.hi with ⟨r,_⟩|⟨r,_⟩
    · exact r.ne'
    rw [Wind.det_rev];exact neg_ne_zero.mpr r.ne'
  rcases sector_edge_or_tip live.pos (live.inner j) L R ne ⟨b,pos,px⟩ ⟨b,pos,py⟩ bx.le by'.le with
    chord|⟨i,ξ,edge,angle,near⟩
  · exact ⟨⟨b,X,Y,pos,left,right,px,py,ax,ay,chord⟩,rfl⟩
  have nz := angle.det ne
  have test := fork_test k emb h live c z out edge angle
    (radial_splay k h.toFixed z.shift_left.left away.1 edge nz.1 near)
    (radial_splay k h.toFixed z.shift_right.left away.2 edge nz.2 near)
  exact ((gap i test).not_ge near).elim

end Oct.Bridge.Rooted.Guarded

