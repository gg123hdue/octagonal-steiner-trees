import BridgeGuardTree
import MarkedEdgeLimit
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


variable {X Y Z : A.Pt} {U V' : XY} {δ σ : ℝ → A.Pt} {b : ℝ}

theorem initial_part (h : Strand A p X Y δ) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (inside : ∀ s ∈ Set.Ioo (0:ℝ) b, A.Interior (δ s)) :
    A.StraightEdge p X (δ b) (Strand.restrict δ 0 b) := by
  have r := h.sub (a:=0) ⟨le_rfl,zero_le_one⟩ ⟨hb.1.le,hb.2⟩
  rw [h.start] at r
  refine ⟨r.start,r.finish,r.cont,r.line,?_⟩
  intro s hs
  simp only [Strand.restrict,mul_zero,zero_add]
  exact inside _ ⟨mul_pos hs.1 hb.1,mul_lt_of_lt_one_left hb.1 hs.2⟩

theorem initial_reg (h : A.StraightEdge p X Y δ) (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    A.StraightEdge p X (δ b) (Strand.restrict δ 0 b) :=
  initial_part ⟨h.start,h.finish,h.cont,h.line⟩ hb
    (fun s hs => h.clear _ ⟨hs.1,hs.2.trans_le hb.2⟩)

theorem det_scale {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ne : Lattice.det U V' ≠ 0) :
    Lattice.det (r • U) (s • V') ≠ 0 := by
  rw [show Lattice.det (r • U) (s • V') = r*s*Lattice.det U V' by simp [Lattice.det];ring]
  exact mul_ne_zero (mul_pos hr hs).ne' ne

theorem strand_diff (h : Strand A p X Y δ) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    A.coords p (δ b) - A.coords p X = b • (A.coords p Y - A.coords p X) := by
  rw [h.line _ hb,mix];module

theorem StrictlyBetween.scale {z : XY} (h : StrictlyBetween U z V') (hb : 0 < b) :
    StrictlyBetween U (b • z) V' := by
  obtain ⟨r,s,hr,hs,rfl⟩ := h
  exact ⟨b*r,b*s,mul_pos hb hr,mul_pos hb hs,by rw [smul_add,smul_smul,smul_smul]⟩

theorem sector_edge_or_tip (hp : Positive A.faces (Motion.Mesh.placement p))
    (base : A.Interior X) (left : A.StraightEdge p X Y δ) (right : A.StraightEdge p X Z σ)
    (ne : Lattice.det U V' ≠ 0)
    (dx : Along (A.coords p Y - A.coords p X) U) (dy : Along (A.coords p Z - A.coords p X) V')
    (bx : A.oct p X Y ≤ b) (by' : A.oct p X Z ≤ b) :
    A.rho 0 p Y Z = G 0 (A.coords p Y - A.coords p Z) ∨
    ∃ i : V, ∃ ξ, A.StraightEdge p X (A.atLabel i) ξ ∧
      StrictlyBetween U (A.coords p (A.atLabel i)-A.coords p X) V' ∧ A.oct p X (A.atLabel i) ≤ b := by
  have L : Strand A p X Y δ := ⟨left.start,left.finish,left.cont,left.line⟩
  have R : Strand A p X Z σ := ⟨right.start,right.finish,right.cont,right.line⟩
  obtain ⟨a,ha,ea⟩ := dx
  obtain ⟨c,hc,ec⟩ := dy
  have D : RadialData A p X Y Z δ σ :=
    ⟨hp,L,R,by rw [ea,ec];exact det_scale ha hc ne,
      fun s hs => (left.clear s hs).1,fun s hs => (right.clear s hs).1,starts_chart hp L R base.1⟩
  obtain ⟨r,F,tr,_,clean,top⟩ := D.homothety
  rcases top with rfl|⟨s,hs,i,eq⟩
  · have edge := tr.top
    rw [left.finish,right.finish] at edge
    exact .inl ((strand_cost edge 0).trans (Rounded.G_sub_comm _ _ _))
  have hr := tr.scale
  have hr' : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  have hs' : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have leg := tr.leg s hs'
  have angle : StrictlyBetween U (A.coords p (F 1 s)-A.coords p X) V' := by
    refine ⟨(1-s)*r*a,s*r*c,mul_pos (mul_pos (sub_pos.mpr hs.2) hr.1) ha,
      mul_pos (mul_pos hs.1 hr.1) hc,?_⟩
    rw [tr.top.line _ hs',L.line _ hr',R.line _ hr',mix,mix,mix,
      ←smul_smul,←smul_smul,←smul_smul,←smul_smul,←ea,←ec]
    module
  have near : A.oct p X (F 1 s) ≤ b := by
    rw [leg.exact_cost,N_sub_comm,tr.top.line _ hs',
      show mix s (A.coords p (δ r)) (A.coords p (σ r))-A.coords p X =
        (1-s) • (A.coords p (δ r)-A.coords p X) + s • (A.coords p (σ r)-A.coords p X) by
          unfold mix;module]
    apply (N_add_le _ _).trans
    rw [N_smul,N_smul,abs_of_nonneg (sub_nonneg.mpr hs'.2),abs_of_nonneg hs'.1,
      N_sub_comm,N_sub_comm (A.coords p (σ r)),show N (A.coords p X - A.coords p (δ r)) = A.oct p X (δ r) by
        simpa only [L.start] using (L.sub (a:=0) ⟨le_rfl,zero_le_one⟩ hr').exact_cost.symm]
    have le := (L.left hr').trans_le (mul_le_of_le_one_left
      (A.polygon.joined _ _ _).nonneg hr.2)
    have re := (R.left hr').trans_le (mul_le_of_le_one_left
      (A.polygon.joined _ _ _).nonneg hr.2)
    have le' := le.trans bx
    have re' := re.trans by'
    rw [show N (A.coords p X - A.coords p (σ r)) = A.oct p X (σ r) by
      simpa only [R.start] using (R.sub (a:=0) ⟨le_rfl,zero_le_one⟩ hr').exact_cost.symm]
    exact (add_le_add (mul_le_mul_of_nonneg_left le' (sub_nonneg.mpr hs'.2))
      (mul_le_mul_of_nonneg_left re' hs'.1)).trans_eq (by ring)
  refine .inr ?_
  refine ⟨i,fun t => F t s,?_⟩
  rw [← eq]
  exact ⟨⟨leg.start,leg.finish,leg.cont,leg.line,fun t ht => clean _ ht _ hs⟩,angle,near⟩

end Oct.Bridge.Rooted.Guarded

