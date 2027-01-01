import BridgeDisjoint
import MotionSegment
/-! A straight lift without internal marks admits a finite face subdivision. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked
open Filter _root_.Topology
open Oct.Motion (mix Mesh)


variable {W : Type} [DecidableEq W] {A : Mesh W} {p : W → (ℝ × ℝ)}
  {x y : A.Pt} {γ : ℝ → A.Pt} {F : Face A.faces} {a b c : ℝ}

namespace Trail

private theorem blend_line (h : A.StraightEdge p x y γ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (fa : γ a ∈ panel A.faces F) (fb : γ b ∈ panel A.faces F)
    (hc : c ∈ Set.Icc a b) :
    ∃ z ∈ panel A.faces F, A.coords p z = A.coords p (γ c) := by
  have hp := sub_pos.mpr hab
  let t := (c - a) / (b - a)
  have low : 0 ≤ t := div_nonneg (sub_nonneg.mpr hc.1) hp.le
  have high : t ≤ 1 := (div_le_one hp).mpr (by linarith [hc.2])
  obtain ⟨z,fz,_,hz⟩ := A.blend p low high fa fb
  refine ⟨z,fz,?_⟩
  rw [hz,h.line a ⟨ha,hab.le.trans hb⟩,h.line b ⟨ha.trans hab.le,hb⟩,
    h.line c ⟨ha.trans hc.1,hc.2.trans hb⟩]
  have he : (1-t)*a+t*b = c := by
    unfold t
    field_simp
    ring
  have mix_eq (u v : (ℝ × ℝ)) :
      mix t (mix a u v) (mix b u v) = mix ((1-t)*a+t*b) u v := by
    unfold mix
    module
  rw [mix_eq,he]

/-- Along a chord of a face, membership in that face persists locally
away from marked endpoints. The star may have arbitrarily large angle
at a label, but every other point has two positive barycentric coordinates. -/
private theorem near [Finite W] (hp : Positive A.faces (Mesh.placement p))
    (h : A.StraightEdge p x y γ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (fa : γ a ∈ panel A.faces F) (fb : γ b ∈ panel A.faces F)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ t in 𝓝 c, t ∈ Set.Icc a b →
      (γ c ∈ panel A.faces F ↔ γ t ∈ panel A.faces F) := by
  have within := eventually_nhdsWithin_iff.mp
    ((h.cont c ⟨hc.1.le,hc.2.le⟩).eventually (A.star_near (γ c)))
  filter_upwards [within] with t step ht
  have star := step ⟨ha.trans ht.1,ht.2.trans hb⟩
  refine ⟨fun fc => ?_,fun ft => A.star_cover star ft⟩
  obtain ⟨z,fz,ez⟩ := blend_line h ha hab hb fa fb ht
  obtain ⟨G,gt⟩ := panel_cover (γ t)
  obtain ⟨i,j,ne,hi,hj⟩ := A.two_positive (γ c) (h.clear c hc).1
  have adj : Adjacent F.val G.val := by
    refine .inr ⟨{i,j},by simp [ne],?_,?_⟩
    · exact Finset.insert_subset (A.pos_mem fc hi)
        (Finset.singleton_subset_iff.mpr (A.pos_mem fc hj))
    · exact Finset.insert_subset (A.pos_mem gt (star i hi))
        (Finset.singleton_subset_iff.mpr (A.pos_mem gt (star j hj)))
  have eq := hp F G adj z fz _ gt (Plane.ext ez)
  exact eq ▸ fz

private theorem propagate (P : ℝ → Prop) (a b c d : ℝ)
    (h : ∀ s ∈ Set.Ioo (0:ℝ) 1,
      ∀ᶠ t in 𝓝 s, t ∈ Set.Icc a b → (P s ↔ P t))
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hd : d ∈ Set.Ioo (0:ℝ) 1)
    (kc : c ∈ Set.Icc a b) (kd : d ∈ Set.Icc a b) (pc : P c) : P d := by
  let v (q : ℝ) := (1-q)*c + q*d
  have bound (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
      v q ∈ Set.Icc a b ∧ v q ∈ Set.Ioo (0:ℝ) 1 := by
    rcases hq with ⟨h₁,h₂⟩
    have h₃ := sub_nonneg.mpr h₂
    unfold v
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · nlinarith [mul_le_mul_of_nonneg_left kc.1 h₃, mul_le_mul_of_nonneg_left kd.1 h₁]
    · nlinarith [mul_le_mul_of_nonneg_left kc.2 h₃, mul_le_mul_of_nonneg_left kd.2 h₁]
    · rcases h₁.eq_or_lt with hz|hx
      · rw [← hz];simpa using hc.1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h₃ hc.1.le) (mul_pos hx hd.1)
    · rcases h₁.eq_or_lt with hz|hx
      · rw [← hz];simpa using hc.2
      · nlinarith [mul_le_mul_of_nonneg_left hc.2.le h₃, mul_lt_mul_of_pos_left hd.2 hx]
  have cv : Continuous v := by unfold v;fun_prop
  have total := Motion.close_chain (fun s t => P (v s) ↔ P (v t))
    (by
      intro s hs
      filter_upwards [(cv.tendsto s).eventually (h (v s) (bound s hs).2)] with t step ht
      exact ⟨fun _ => (step (bound t ht).1).symm,fun _ => step (bound t ht).1⟩)
    (fun _ _ _ _ _ i j => i.trans j)
  simpa [v] using total.mp (by simpa [v] using pc)


/-- Either endpoint can be at a multiply developed label. Only a
subinterval with both endpoints labelled needs to be subdivided first. -/
private theorem covers [Finite W] (hp : Positive A.faces (Mesh.placement p))
    (h : A.StraightEdge p x y γ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (short : b - a < 1)
    (fa : γ a ∈ panel A.faces F) (fb : γ b ∈ panel A.faces F) :
    ∀ u ∈ Set.Icc a b, γ u ∈ panel A.faces F := by
  intro u hu
  obtain ⟨au,ub⟩ := hu
  rcases au.eq_or_lt with rfl|au
  · exact fa
  rcases ub.eq_or_lt with rfl|ub
  · exact fb
  have oi : u ∈ Set.Ioo (0:ℝ) 1 := ⟨ha.trans_lt au,ub.trans_le hb⟩
  have step := fun s hs => near hp h ha hab hb fa fb (c := s) hs
  by_cases hz : 0 < a
  · exact propagate (fun v => γ v ∈ panel A.faces F) a b a u step
      ⟨hz,hab.trans_le hb⟩ oi ⟨le_rfl,hab.le⟩ ⟨au.le,ub.le⟩ fa
  · exact propagate (fun v => γ v ∈ panel A.faces F) a b b u step
      ⟨ha.trans_lt hab,by linarith⟩ oi ⟨hab.le,le_rfl⟩ ⟨au.le,ub.le⟩ fb

/-- A straight lift in a non-injectively developed disk has a finite
face itinerary, with each piece contained in a closed panel. -/
theorem subdivision [Finite W] (hp : Positive A.faces (Mesh.placement p))
    (h : A.StraightEdge p x y γ) : ∃ L, Split γ 0 1 L := by
  apply Motion.close_chain (fun s t => ∃ L, Split γ s t L)
  · intro s hs
    have near := eventually_nhdsWithin_iff.mp ((h.cont s hs).eventually (A.star_near (γ s)))
    filter_upwards [near,Ioo_mem_nhds (show s - 1 < s by linarith)
      (show s < s + 1 by linarith)] with t step ht kt
    obtain ⟨F,ft⟩ := panel_cover (γ t)
    have fs := A.star_cover (step kt) ft
    refine ⟨fun ts => ⟨[(t,s,F)],.cons ts ?_ (.nil s)⟩,
      fun st => ⟨[(s,t,F)],.cons st ?_ (.nil t)⟩⟩
    · exact covers hp h kt.1 ts hs.2 (by linarith [ht.1]) ft fs
    · exact covers hp h hs.1 st kt.2 (by linarith [ht.2]) fs ft
  · rintro _ _ _ _ _ ⟨_,l⟩ ⟨_,r⟩
    exact ⟨_,l.append r⟩

end Trail


end Oct.Bridge.Rooted
