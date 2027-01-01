import MotionSpokeReach

/-! The separating spoke has zero barycentric sweep. Its geometric
sign is strict, so that endpoint rays with nonnegative geometric
sign lie strictly on their respective abstract sides. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V}
    {z h : V} {X Y : T.Pt} {p : V → XY} {H : Form}

theorem supported_vec (hzh : z ≠ h) (s : T.supported X z h) (p : V → XY) :
    vec p z X = X.val h • (p h - p z) := by
  have sum := Mesh.supported_sum s hzh
  have repr : T.coords p X = X.val z • p z + X.val h • p h := by
    change ∑ k ∈ vertices T.faces, X.val k • p k = _
    have sub : ({z,h} : Finset V) ⊆ vertices T.faces := fun k _ => T.full k
    rw [← Finset.sum_subset sub (f:=fun k => X.val k • p k) (by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [s _ hk.1 hk.2,zero_smul])]
    simp [hzh]
  unfold vec
  rw [repr,show X.val z = 1-X.val h by linarith]
  module

theorem supported_negative (side : H (p h - p z) < 0)
    (s : T.supported X z h) (nz : X ≠ T.atLabel z) : H (vec p z X) < 0 := by
  have ne : z ≠ h := fun e => by simp [e] at side
  have pos : 0 < X.val h := by
    apply lt_of_le_of_ne (Mesh.nn X _)
    intro zero
    exact nz (Mesh.concentrated fun i iz => if b : i = h then b.symm ▸ zero.symm
      else s i iz b)
  rw [supported_vec ne s,map_smul,smul_eq_mul]
  exact mul_neg_of_pos_of_neg pos side

namespace Order
variable (o : Order T z)

def cut (h i : V) : ℝ :=
  if i = z then 0 else if o.r i < o.r h then 1 else if o.r h < o.r i then -1 else 0

theorem left {i : V} : 0 < o.cut h i ↔ i ≠ z ∧ o.r i < o.r h := by
  unfold cut
  split_ifs <;> norm_num <;> grind

theorem right {i : V} : o.cut h i < 0 ↔ i ≠ z ∧ o.r h < o.r i := by
  unfold cut
  split_ifs <;> norm_num <;> grind

theorem cut_zero (edge : T.shares z h) (e : T.sweep (o.cut h) X = 0) :
    T.supported X z h := by
  obtain ⟨f,hf⟩ := panel_cover X
  rcases Mesh.balance_zero e with eq|⟨i,j,hi,hj,u,v⟩
  · intro i iz ih
    apply le_antisymm _ (Mesh.nn X _)
    apply le_of_not_gt
    intro hp
    have hz := eq i hp
    rcases lt_or_gt_of_ne (o.one.ne ih) with k|k
    · exact (o.left.mpr ⟨iz,k⟩).ne hz.symm
    · exact (o.right.mpr ⟨iz,k⟩).ne hz
  · obtain ⟨iz,a⟩ := o.left.mp u
    obtain ⟨jz,b⟩ := o.right.mp v
    exact (o.barrier edge ⟨f,T.pos_mem hf hi,T.pos_mem hf hj⟩ iz jz a b).elim

theorem split {f g : Face T.faces} (F G : o.Panel) (fa : F.f = f) (ga : G.f = g)
    (hp : Positive T.faces (Mesh.placement p)) (hx : X ∈ panel T.faces f)
    (hy : Y ∈ panel T.faces g) (e : o.r F.b ≤ o.r G.b)
    (hu : 0 < H (vec p z X)) (hv : 0 ≤ H (vec p z Y)) (nz : Y ≠ T.atLabel z)
    (hide : ¬ Visible p z X Y) :
    ∃ r, T.shares z r ∧ H (p r - p z) < 0 ∧
      0 < T.sweep (o.cut r) X ∧ T.sweep (o.cut r) Y < 0 := by
  subst f g
  obtain ⟨P,hP,r,edge,lo,hi,hr⟩ := F.hidden G hp hx hy e hu hv hide
  have xn : X ≠ T.atLabel z := fun eq => by simp [eq] at hu
  refine ⟨r,edge,hr,lt_of_le_of_ne ?_ ?_,lt_of_le_of_ne ?_ ?_⟩
  · refine Finset.sum_nonneg fun i _ => ?_
    rcases (Mesh.nn X i).eq_or_lt with k|k
    · rw [← k,mul_zero]
    refine mul_nonneg (le_of_not_gt fun v => ?_) k.le
    obtain ⟨iz,a⟩ := o.right.mp v
    have mem := T.pos_mem hP k
    rw [P.tri.eq] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with ez|ea|eb
    · exact iz ez
    · exact (P.lt.le.trans lo).not_gt (ea ▸ a)
    · exact lo.not_gt (eb ▸ a)
  · exact fun eq => hu.le.not_gt (supported_negative hr (o.cut_zero edge eq.symm) xn)
  · refine Finset.sum_nonpos fun i _ => ?_
    rcases (Mesh.nn Y i).eq_or_lt with k|k
    · rw [← k,mul_zero]
    refine mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt fun v => ?_) k.le
    obtain ⟨iz,a⟩ := o.left.mp v
    have mem := T.pos_mem hy k
    rw [G.tri.eq] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with ez|ea|eb
    · exact iz ez
    · exact hi.not_gt (ea ▸ a)
    · exact (hi.trans G.lt.le).not_gt (eb ▸ a)
  · exact fun eq => hv.not_gt (supported_negative hr (o.cut_zero edge eq) nz)

end Order

theorem separate {f g : Face T.faces} (hp : Positive T.faces (Mesh.placement p))
    (zf : z ∈ f.val) (zg : z ∈ g.val)
    (hx : X ∈ panel T.faces f) (hy : Y ∈ panel T.faces g)
    (hu : 0 < H (vec p z X)) (hv : 0 ≤ H (vec p z Y)) (nz : Y ≠ T.atLabel z)
    (hide : ¬ Visible p z X Y) :
    ∃ (o : Order T z) (r : V), T.shares z r ∧ H (p r - p z) < 0 ∧
      0 < T.sweep (o.cut r) X ∧ T.sweep (o.cut r) Y < 0 := by
  obtain ⟨o⟩ := order_exists T z
  obtain ⟨F,hF⟩ := Order.panel_exists o zf
  obtain ⟨G,hG⟩ := Order.panel_exists o zg
  rcases le_or_gt (o.r F.b) (o.r G.b) with e|e
  · exact ⟨o,o.split F G hF hG hp hx hy e hu hv nz hide⟩
  have le : o.rev.r F.rev.b ≤ o.rev.r G.rev.b := by
    have k := G.lt.trans_le (G.farther F e)
    simp only [Order.Panel.rev,Order.rev]
    omega
  exact ⟨o.rev,o.rev.split F.rev G.rev hF hG hp hx hy le hu hv nz hide⟩

end Oct.Motion.Spoke
