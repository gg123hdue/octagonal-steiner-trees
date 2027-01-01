import OctCritical
/-! Formal reduction of the marked octagonal problem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset
open scoped Classical

variable {V : Type} [DecidableEq V] {D B : Complex V} {s t : Finset (Label D)}
  {x : V → Vec} {i o : Label D} {m j k : ℕ} {R r : ℝ}


def Centred (D : Complex V) (s : Finset (Label D)) (x : V → Vec) :=
  ∀ i ∈ vertices D, ∀ o ∈ s, dist (x i) (x o.val) ≤ cost D s x

def RadiusBound (m j : ℕ) (R : ℝ) (k : ℕ) : Prop :=
  ∀ {D : Complex (Fin k)} {s : Finset (Label D)} {x : Fin k → Vec},
    Polygon D → Positive D (dev x) → vertices D = univ → s.card=m →
    R * cost D s x < alpha * charge D s j x → Centred D s x

theorem rename_inj {D B : Complex V} (e : vertices D = vertices B) :
    Function.Injective (rename e) :=
  Function.LeftInverse.injective (g:=rename e.symm) (rename_back e)

theorem same_cost (g : SameDisk D B (dev x)) (s : Finset (Label D)) :
    cost B (s.image (rename g.boundary.same)) x = cost D s x := g.steiner s
theorem same_charge (g : SameDisk D B (dev x)) (s : Finset (Label D)) (j : ℕ) :
    charge B (s.image (rename g.boundary.same)) j x = charge D s j x :=
  g.comparison (rail_rounded j) s

section Full
variable {D B : Complex (Fin k)} {s : Finset (Label D)} {x : Fin k → Vec} {o : Label D}

theorem size_full (u : vertices D = univ) : (vertices D).card=k := by
  rw [u,card_univ,Fintype.card_fin]

theorem RadiusBound.closed (r0 : RadiusBound m j R k) (a : Minimal m j R k)
    (h : Polygon D) (v : Valid D (dev x)) (u : vertices D=univ) (c : s.card=m)
    (b : R * cost D s x < alpha * charge D s j x) : Centred D s x := by
  obtain ⟨B,g,pos,_⟩ := a.replace h v (size_full u) ((bad_unfold a.large).mpr ⟨s,c.le,b⟩)
  have f := g.boundary.same
  have d : (s.image (rename f)).card = m := (card_image_of_injective _ (rename_inj f)).trans c
  have z := r0 g.disk pos (f.symm.trans u) d (by rw [same_cost g,same_charge g];exact b)
  intro i hi o ho
  rw [← same_cost g s]
  exact z i (f ▸ hi) _ (mem_image_of_mem _ ho)

def place (x : Fin k → Vec) (o : Fin k) (c : ℝ) (i : Fin k) : Vec :=
  c⁻¹ • (x i - x o)

theorem placed (x : Fin k → Vec) (o : Fin k) (c : ℝ) :
    Dilate c⁻¹ x (place x o c) := ⟨x o,fun _ => rfl⟩

theorem place_norm (z : Centred D s x) (u : vertices D=univ) (ho : o ∈ s)
    (p : 0 < cost D s x) : ‖place x o.val (cost D s x)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [place,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p,mul_one,
    ← dist_eq_norm]
  exact z i (by rw [u];exact mem_univ i) _ ho

theorem normalized (h : Polygon D) (v : Valid D (dev x)) (u : vertices D=univ)
    (c : s.card=m) (ho : o ∈ s) (z : Centred D s x) (p : 0 < cost D s x) (j : ℕ) :
    ∃ w ∈ scores (Fin k) m j, w.1 = alpha * charge D s j x / cost D s x := by
  let y := place x o.val (cost D s x)
  have b := placed x o.val (cost D s x)
  have fit : y ∈ feasible D s o := by
    refine ⟨⟨⟨?_,b.valid v⟩,?_⟩,?_⟩
    · apply Metric.mem_closedBall.mpr
      rw [dist_zero_right]
      exact (place_norm z u ho p).trans (by norm_num)
    · change cost D s y ≤ 1
      rw [show cost D s y = _ from b.cost_eq (inv_pos.mpr p) h s,inv_mul_cancel₀ p.ne']
    · change y o.val = 0
      simp [y,place]
  refine ⟨trial D s j y,mem_scores.mpr ⟨D,s,o,⟨h,u,c,ho⟩,y,fit,rfl⟩,?_⟩
  change alpha * charge D s j y = _
  rw [show charge D s j y = _ from b.charge_eq (inv_pos.mpr p) h s j,div_eq_mul_inv]
  ring

theorem RadiusBound.score (r0 : RadiusBound m j R k) (a : Minimal m j R k)
    (h : Polygon D) (v : Valid D (dev x)) (u : vertices D=univ) (c : s.card=m)
    (b : R * cost D s x < alpha * charge D s j x) :
    ∃ w ∈ scores (Fin k) m j, w.1 = alpha * charge D s j x / cost D s x := by
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < s.card from
    by have := a.first.three; omega)
  exact normalized h v u c ho (r0.closed a h v u c b) (a.pos h b) j

theorem RadiusBound.best (r0 : RadiusBound m j R k) (a : Minimal m j R k) :
    ∃ (D : Complex (Fin k)) (s : Finset (Label D)) (o : Label D) (x : Fin k → Vec),
      Winner D s o m j x ∧ R < alpha * charge D s j x := by
  obtain ⟨C,t,y,h,v,u,c,b⟩ := a.full
  obtain ⟨w,hw,e⟩ := r0.score a h v u c b
  obtain ⟨D,s,o,x,win,l⟩ := winner hw
  rw [e] at l
  exact ⟨D,s,o,x,win,((lt_div_iff₀ (a.pos h b)).mpr b).trans_le l⟩

end Full
end Oct.Extremal
