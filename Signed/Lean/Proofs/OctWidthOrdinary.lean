import OctWidthAngles

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Oct.Recover.Precise
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z z' : Plane}
    {d e : ℝ} {v w : V} {F G : V → V} {i j : ℕ}


theorem band {c : ℝ} (nc : 0 ≤ c) : 2*c ≤ (2+r)*c := by
  linarith only [mul_nonneg (show 0 ≤ r by linarith [r_lo]) nc]

private theorem strict_loss {c : ℝ} (nn : 0 ≤ c) (pos : (2+r)*c < e) (lt : e+(2+r)*c < d) :
    N (d • (-Model.b) - e • (-Model.c)) + c < d := by
  have pe : 2*c < e := (band nn).trans_lt pos
  have de : 0 < d-e := by linarith only [lt,band nn,nn]
  have r1 : 0 < r*e := mul_pos (by linarith [r_lo]) (by linarith)
  have r2 : 0 < r*(d-e) := mul_pos (by linarith [r_lo]) de
  have r3 := mul_pos (show 0 < r-1 by linarith [r_lo]) (show 0 < e by linarith)
  have c1 : c < (1-u)*(d-e) := lt_of_not_ge (fun bad => by linarith only [chi_gap.mp bad,lt])
  unfold u at c1
  rw [← lt_sub_iff_add_lt,N_as_max,max_lt_iff]
  simp [Model.b,Model.c,q]
  rw [abs_of_neg (by linarith only [pe,de,r1,r2,nn]),
    abs_of_neg (by linarith only [pe,de,r1,r2,nn,r3])]
  constructor <;> linarith only [congrArg (fun x : ℝ => x*d) r_sq,
    congrArg (fun x : ℝ => x*e) r_sq,c1,pe]
theorem aligned_tips (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (da : Facing a z x F) (db : Facing b z' y G)
    (ab : ∀ v, G v = -F v) (near : (2+r)*dist z z' < min a.scale b.scale) :
    x.pt-z.pt = (a.scale/2) • F sw ∧ a.scale ≤ b.scale + (2+r)*dist z z' := by
  have k : b.Contact z' (F (-Model.c)) := by
    rw [da.move.neg,← ab]
    exact db.cover _ (by simp [probes])
  have nn : 0 ≤ dist z z' := dist_nonneg
  constructor
  · refine da.edge.resolve_right (fun e => near.not_ge ?_)
    exact contact_apart h ha hb ne da.site db.site e k (by rw [sub_self,N_zero];exact u_pos.le)
  have s := contact_bound h ha hb ne da.site db.site (by linarith only [near,nn,band nn])
    (da.cover (-Model.b) (by simp [probes])) k
  rw [← da.move.scalar,← da.move.scalar,← da.move.sub,da.move.norm] at s
  by_contra! lt
  exact (strict_loss nn (lt_min_iff.mp near).2 lt).not_ge ((le_max_left _ _).trans s)

theorem near_ordinary (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (za : Ordinary a z) (zb : Ordinary b z')
    (mx : (z,x) ∈ a.rods) (my : (z',y) ∈ b.rods)
    (near : (2+r)*dist z z' < min a.scale b.scale) :
    |a.scale-b.scale| ≤ (2+r)*dist z z' ∧
    ∃ v : V, N v = 1 ∧ x.pt-z.pt = (a.scale/2) • v ∧
      y.pt-z'.pt = (b.scale/2) • (-v) := by
  obtain ⟨F,f⟩ := ordinary_info za mx
  obtain ⟨G,g⟩ := ordinary_info zb my
  have r := near_frames h ha hb ne f g near
  have r' : ∀ v, F v = -G v := by intro v;rw [r,neg_neg]
  obtain ⟨edge,m⟩ := aligned_tips h ha hb ne f g r near
  obtain ⟨w,n⟩ := aligned_tips h hb ha ne.symm g f r' (by rw [dist_comm,min_comm];exact near)
  rw [dist_comm] at n
  refine ⟨abs_le.mpr ⟨by linarith only [n],by linarith only [m]⟩,F sw,?_,edge,?_⟩
  · rw [f.move.norm]
    simp [N,sw,abs_of_pos u_pos,q,u]
    nlinarith only [r_sq]
  rw [w,r]


end Oct.Recover.Precise
#print axioms Oct.Recover.Precise.near_ordinary
