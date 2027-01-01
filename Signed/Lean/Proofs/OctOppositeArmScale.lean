import OctOppositeArmModel

/-! Two critical cross distances of co-oriented model tips. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z : Plane}
    {d e : ℝ} {v w : V} {F G : V → V}

theorem shorten (pos : 0 < e) (lt : e < d) :
    N (d • (-Model.b) - e • (-Model.c)) < d := by
  have aux := mul_pos (sub_pos.mpr (show 2 < 2*r by linarith only [r_lo])) pos
  have bonus := mul_pos (show 0 < 2-r by linarith only [r_hi]) (sub_pos.mpr lt)
  have more := mul_pos (show 0 < r by linarith only [r_lo]) (sub_pos.mpr lt)
  rw [N_as_max,max_lt_iff]
  simp [Model.b,Model.c,q]
  rw [abs_of_neg (by linarith only [pos,lt,aux,more]),
    abs_of_neg (by linarith only [pos,lt,aux,more])]
  constructor <;> linarith only [congrArg (fun x : ℝ => x*d) r_sq,
    congrArg (fun x : ℝ => x*e) r_sq,bonus,pos]

theorem scale_le_of_side (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) (za : z ∈ a.sites) (zb : z ∈ b.sites)
    (hf : Move F) (left : a.Contact z (F (-Model.b)))
    (right : b.Contact z (F (-Model.c))) : a.scale ≤ b.scale := by
  obtain ⟨n,x,hx,u⟩ := left
  obtain ⟨m,y,hy,w⟩ := right
  have nz {p : Plane} {c : Block} {t : V} (l : N t = 1)
      (g : p.pt - z.pt = c.scale • t) : p ≠ z := by
    intro eq
    have k := congrArg N g
    rw [eq,sub_self,N_zero,N_smul,abs_of_pos c.pos,l,mul_one] at k
    exact c.pos.ne k
  have t := h.cross_scale ha hb ne za zb hx hy (nz n u) (nz m w)
  rw [Plane.dist_def,← sub_sub_sub_cancel_right x.pt y.pt z.pt,u,w,
    ← hf.scalar,← hf.scalar,← hf.sub,hf.norm] at t
  by_contra! bad
  exact (shorten b.pos bad).not_ge ((le_max_left _ _).trans t)

end Oct.Recover
