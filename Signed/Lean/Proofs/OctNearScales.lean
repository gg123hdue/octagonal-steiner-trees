import OctNearOrdinary

/-! In opposite frames, scale differences are controlled by the
distance between the attachment sites. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z z' : Plane}
    {d e : ℝ} {v w : V} {F G : V → V} {i j : ℕ}

private theorem strict_loss {c : ℝ} (nn : 0 ≤ c) (pos : 16*c < e) (lt : e+4*c < d) :
    N (d • (-Model.b) - e • (-Model.c)) + c < d := by
  have aux := mul_pos (sub_pos.mpr (show 2 < 2*r by linarith only [r_lo]))
    (show 0 < e by linarith only [pos,nn])
  have bonus := mul_pos (show 0 < 3/2-r by linarith only [r_hi])
    (show 0 < d-e by linarith only [nn,lt])
  have more := mul_pos (show 0 < r by linarith only [r_lo])
    (show 0 < d-e by linarith only [nn,lt])
  rw [← lt_sub_iff_add_lt,N_as_max,max_lt_iff]
  simp [Model.b,Model.c,q]
  rw [abs_of_neg (by linarith only [pos,lt,aux,more,nn]),
    abs_of_neg (by linarith only [pos,lt,aux,more,nn])]
  constructor <;> linarith only [congrArg (fun x : ℝ => x*d) r_sq,
    congrArg (fun x : ℝ => x*e) r_sq,bonus,pos,lt,nn]

theorem aligned_tips (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (da : Facing a z x F) (db : Facing b z' y G)
    (ab : ∀ v, G v = -F v) (near : 16*dist z z' < min a.scale b.scale) :
    x.pt-z.pt = (a.scale/2) • F sw ∧ a.scale ≤ b.scale + 4*dist z z' := by
  have k : b.Contact z' (F (-Model.c)) := by
    rw [da.move.neg,← ab]
    exact db.cover _ (by simp [probes])
  have nn : 0 ≤ dist z z' := dist_nonneg
  constructor
  · refine da.edge.resolve_right (fun e => near.not_ge ?_)
    exact contact_apart h ha hb ne da.site db.site e k (by rw [sub_self,N_zero];norm_num)
  have s := contact_bound h ha hb ne da.site db.site (by linarith only [near,nn])
    (da.cover (-Model.b) (by simp [probes])) k
  rw [← da.move.scalar,← da.move.scalar,← da.move.sub,da.move.norm] at s
  by_contra! lt
  exact (strict_loss nn (lt_min_iff.mp near).2 lt).not_ge ((le_max_left _ _).trans s)

end Oct.Recover
