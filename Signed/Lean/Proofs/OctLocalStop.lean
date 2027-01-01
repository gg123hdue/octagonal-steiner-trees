import OctLocalMatch
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace Oct.LocalBound
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Model Oct.Firm
open scoped Classical
local notation "V" => ℝ × ℝ
variable {x y t D M : ℝ}

open Sector
variable {s t' : Finset Plane} {P Q : List Block}
  {a b c d a' b' : Block} {A B : Assembly.Matrix} {i j z : Plane}

open Oct.Proximity

theorem another (_ma : a ∈ P) (_za : z ∈ a.sites) (no : ¬ Leaf P z) :
    ∃ b ∈ P, a ≠ b ∧ z ∈ b.sites := by
  by_contra! h
  apply no
  have eq : ∀ b ∈ P, z ∈ b.sites → a=b := fun b mb zb => by
    by_contra ne
    exact h b mb ne zb
  exact fun b mb zb c mc zc => (eq b mb zb).symm.trans (eq c mc zc)

theorem incompatible (link : a.place p₂ = b.place p₀) : a.sites ≠ b.sites := by
  intro same
  rcases Block.name_cases same.symm with h|h
  · rw [h] at link
    have m := d02
    rw [a.inj link,dist_self] at m
    norm_num at m
  rw [h,a.opp_p0] at link
  have m := d25
  rw [a.inj link,dist_self] at m
  linarith [u_pos]

theorem additional (n : Fit b d D)
    (link : a.place p₂ = b.place p₀) (link' : c.place p₂ = d.place p₀)
    (orient : ∀ v, b.orient v = a.orient (turn v))
    (old : a.scale=b.scale) (fresh : c.scale=d.scale)
    (coord : (c.place p₂).pt-(a.place p₂).pt = a.orient (shift x y (c.scale-a.scale) p₂)) :
    Stop x y (c.scale-a.scale) D := by
  obtain ⟨u0,h⟩ := (n.junctions J₃ (by simp [Firm.nodes])).2.2.2
  have expr := n.shift J₃ p₀
  rw [← link,← link',coord,← old,← fresh,orient,← a.symmetry.scalar,← a.symmetry.add_eq] at expr
  rw [← neg_sub,expr,orient,← a.symmetry.neg,← a.symmetry.scalar,← a.symmetry.add_eq,
    a.symmetry.norm] at h
  have z := (fst_le_N _).trans h
  have coord1 (t : ℝ) :
      (-(shift x y t p₂ + t • turn (J₃.pt-p₀.pt)) + u0 • turn (u,u)).1 =
        -(x-(3+5*r)/4*t) := by
    simp [shift,turn,J₃,J₂,J₁,J₀,p₀,p₂,Model.c,Model.w,u]
    linear_combination (t/4)*r_sq
  rw [coord1,abs_neg] at z
  exact z

theorem at_shared (p : Layout s A P) (q : Layout t' B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (sa : a'.sites=a.sites) (mb : b ∈ Q) (sc : c.sites=b.sites)
    (fit : Fit a' c D)
    (coord : (c.place p₂).pt-(a'.place p₂).pt = a'.orient (shift x y (c.scale-a'.scale) p₂))
    (no : ¬ Leaf P (a'.place p₂)) : Stop x y (c.scale-a'.scale) D := by
  have i2 : p₂ ∈ Model.six := by simp [Model.six]
  have i0 : p₀ ∈ Model.six := by simp [Model.six]
  obtain ⟨e,me,ne,ze⟩ := another ma (mark_of_tip sa i2) no
  obtain ⟨f,hf,link,o,scale⟩ := paired_name p.incidence ma me ne sa ze
  obtain ⟨g,mg,h,sh,n⟩ := get_match p q hd pq qp lp lq me hf
  have hit : c.place p₂ = h.place p₀ := by
    apply close_sites q lq (q.tree.cover.member mb (mark_of_tip sc i2))
      (q.tree.cover.member mg (mark_of_tip sh i0))
    have first := fit.ends p₂ i2
    rw [link,dist_comm] at first
    linarith only [hd,first,n.fit.ends p₀ i0,dist_triangle (c.place p₂) (f.place p₀) (h.place p₀)]
  have sep : b ≠ g := by
    intro eq
    exact incompatible hit (sc.trans (eq ▸ sh.symm))
  have orient (v : V) : h.orient v = c.orient (turn v) := by rw [fit.orient,n.fit.orient,o]
  exact additional n.fit link hit o scale (joint_scale q.incidence mb mg sep sc sh orient hit) coord

end Oct.LocalBound
