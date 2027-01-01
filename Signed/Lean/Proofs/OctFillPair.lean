import OctFillMiddle
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Fill
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.GridProof Oct.Proximity Oct.Model Oct.Switch

variable {F : V → V} {C U : Finset Grid} {i j : Grid}




private theorem cascade {c : Finset Plane} (hf : Move F)
    (keep : ∀ y∈corners a, reach F c y) (old : x∈a.sites) : reach F c x := by
  obtain ⟨y,my,ey⟩ := cover_corners hf old
  obtain ⟨w,mw,ew⟩ := keep y my
  exact ⟨_,mw,ey.trans ew⟩

private theorem prune_corner (p : Incidence s P) (ha : a∈P) (hb : b∈P)
    (cover : ∀ x ∈ s, x∈a.sites ∨ x∈b.sites)
    (u : Plane) (hu : u∈corners a)
    (avoid : ∀ F, Move F → reach F ((corners a).erase u ∪ corners b) u) : Outlet s := by
  let c := (corners a).erase u ∪ corners b
  have subsites : c ⊆ s := union_subset
    ((erase_subset _ _).trans (corner_sites.trans (p.cover.member ha)))
    (corner_sites.trans (p.cover.member hb))
  have small : c.card < 8 := by
    have bd := card_union_le ((corners a).erase u) (corners b)
    rw [card_erase_of_mem hu] at bd
    have one := small_corners a
    have two := small_corners b
    unfold c;omega
  apply representatives ⟨_,p.cover.member ha (corner_sites hu)⟩ subsites _ small
  intro i x hx
  rcases cover _ hx with h|h
  · refine cascade (spin_move i.val) ?_ h
    intro y my
    by_cases e : y=u
    · subst y;exact avoid _ (spin_move _)
    exact ⟨y,mem_union_left _ (mem_erase.mpr ⟨e,my⟩),le_rfl⟩
  exact cascade (spin_move i.val) (fun y my => ⟨y,mem_union_right _ my,le_rfl⟩) h

theorem adjacent (p : Incidence s P) (ha : a∈P) (hb : b∈P) (ne : a≠b)
    (cover : ∀ x∈s, x∈a.sites ∨ x∈b.sites) (za : z∈a.sites) (zb : z∈b.sites) : Outlet s := by
  have flip (x : Plane) (hx : x∈s) := (cover _ hx).symm
  rcases middle_or_corner za with ma|ca
  · rcases middle_or_corner zb with mb|cb
    · rcases le_total a.scale b.scale with lt|gt
      · obtain ⟨u,hu,cut⟩ := drop_tip p ha hb ne za zb ma mb lt
        exact prune_corner p ha hb cover u hu cut
      obtain ⟨u,hu,cut⟩ := drop_tip p hb ha ne.symm zb za mb ma gt
      exact prune_corner p hb ha flip u hu cut
    apply prune_corner p hb ha flip z cb
    exact fun F hf => cascade hf (fun y my => ⟨_,mem_union_right _ my,le_rfl⟩) za
  apply prune_corner p ha hb cover z ca
  exact fun F hf => cascade hf (fun y my => ⟨_,mem_union_right _ my,le_rfl⟩) zb

private theorem singleton (p : Layout s A P) (n : P.length ≤ 1) : ∃ a, s=a.sites ∧ P=[a] := by
  cases p with
  | one a => exact ⟨a,rfl,rfl⟩
  | join _ p q _ =>
    have l := p.size.1
    have r := q.size.1
    rw [List.length_append] at n
    omega

theorem two (p : Layout s A P) (n : P.length ≤ 2) : Outlet s := by
  cases p with
  | one a => exact block_outlet _
  | @join s l t z A B P Q d p q test =>
    have hl := p.size.1
    have hr := q.size.1
    rw [List.length_append] at n
    obtain ⟨a,rfl,rfl⟩ := singleton p (by omega)
    obtain ⟨b,rfl,rfl⟩ := singleton q (by omega)
    have h := Layout.join d p q test
    have ne : a≠b := by simpa using h.nodup
    exact adjacent h.incidence (by simp) (by simp) ne (fun _ hx => d.either hx) d.both.1 d.both.2

def Budget (m : ℕ) (K : ℝ) : Prop :=
  ∀ {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block},
    Layout s A P → Layout t B Q → P.length≤m → Q.length≤m →
      Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ K * Metric.hausdorffDist (ink P) (ink Q)

theorem small_budget {m : ℕ} {K : ℝ} (nn : 0 ≤ K) (hm : m ≤ 3) :
    Fixed m K ↔ Budget m K := by
  constructor
  · intro rule s t A B P Q p q lp lq
    apply transfer_tip nn rule p q lp lq
    · exact (lt_or_eq_of_le lp).imp (fun e => two p (by omega)) id
    exact (lt_or_eq_of_le lq).imp (fun e => two q (by omega)) id
  exact fun rule _ _ _ _ _ _ p q lp lq => rule p q lp.le lq.le

end Oct.Fill
#print axioms Oct.Fill.two
#print axioms Oct.Fill.small_budget
