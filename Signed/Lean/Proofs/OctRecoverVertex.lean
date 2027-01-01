import OctRecoverRay
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}


theorem common_line {e : Plane × Plane} (nd : N d = 1) (hl : 0 < l)
    (hx : x ∈ Plane.chords.join e.1 e.2) (hy : go x d l ∈ Plane.chords.join e.1 e.2) :
    d = (dist e.1 e.2)⁻¹ • (e.2.pt-e.1.pt) ∨ d = -((dist e.1 e.2)⁻¹ • (e.2.pt-e.1.pt)) := by
  obtain ⟨i,_,rfl⟩ := hx
  obtain ⟨j,_,eq⟩ := hy
  have u := congrArg (fun z : Plane => z.pt - (Plane.segmentMap e.1 e.2 i).pt) eq
  simp only [go_sub] at u
  simp only [Plane.segmentMap,add_sub_add_left_eq_sub,← sub_smul] at u
  have q := congrArg N u
  rw [N_smul,N_smul,abs_of_pos hl,nd,mul_one] at q
  have m : N (e.2.pt-e.1.pt) = dist e.1 e.2 := N_sub_comm _ _
  rw [m] at q
  have pos : 0 < dist e.1 e.2 := pos_of_mul_pos_right (q.symm ▸ hl) (abs_nonneg _)
  have n : j-i ≠ 0 := by intro bad;rw [bad,abs_zero,zero_mul] at q;linarith
  have test : d = (l⁻¹*(j-i)) • (e.2.pt-e.1.pt) := by rw [mul_smul,u,inv_smul_smul₀ hl.ne']
  rw [test,← q,mul_inv]
  rcases lt_or_gt_of_ne n with neg|positive
  · right;rw [abs_of_neg neg,inv_neg,neg_mul,neg_mul,neg_smul]
    congr 1;field_simp
  left;rw [abs_of_pos positive]
  congr 1;field_simp

theorem fork_vertex (h : Layout s A P) (m : Seen P x d) (n : Seen P x f)
    (nd : N d = 1) (nf : N f = 1) (neq : d ≠ f) (opp : d ≠ -f) : Vertex P x := by
  obtain ⟨e,he,a,l,hl,v⟩ := m
  obtain ⟨i,hi,b,k,hk,w⟩ := n
  by_cases same : i = e
  · subst i
    have p := common_line nd hl a v
    have q := common_line nf hk a w
    grind
  exact ⟨_,hi,(Direct.CutImage.contact (live h).least hi he same (positive hi) (positive he) b a).1⟩

theorem Shot.vertex (m : Shot P x d l) : Vertex P x := by
  obtain ⟨a,ha,edge⟩ := m
  obtain ⟨e,me,_,h⟩ := edge.member ha
  exact ⟨e,me,h.imp (fun j => j.1.symm) (fun j => j.2.symm)⟩

theorem Shot.flip (m : Shot P x d l) : Shot P (go x d l) (-d) l := by
  obtain ⟨a,ha,edge⟩ := m
  exact ⟨_,ha,by rw [go_back];exact Or.symm edge⟩

theorem Shot.clip (h : Layout s A P) (m : Shot P x d l) (nd : N d = 1)
    (hk : 0 < k) (v : Vertex P (go x d k)) : l ≤ k := by
  by_contra! bad
  obtain ⟨a,ha,edge⟩ := m
  obtain ⟨e,me,eq,g⟩ := edge.member ha
  have stop := v.endpoint h me (eq ▸ go_join _ _ (hk.trans bad) hk.le bad.le)
  have ne := go_diff x nd hk
  have different : go x d k ≠ go x d l := by
    intro same
    have r := go_dist x nd hk.le
    rw [same,go_dist x nd (hk.trans bad).le] at r;linarith
  grind

theorem Shot.unique (h : Layout s A P) (m : Shot P x d l) (n : Shot P x d k)
    (nd : N d = 1) (hl : 0 < l) (hk : 0 < k) : l = k :=
  le_antisymm (m.clip h nd hk n.flip.vertex) (n.clip h nd hl m.flip.vertex)

theorem Shot.mid (h : Layout s A P) (m : Shot P x d l) (n : Shot P (go x d l) (-d) k)
    (nd : N d = 1) (hl : 0 < l) (hk : 0 < k) : k = l :=
  n.unique h m.flip (by rw [N_neg,nd]) hk hl

end Oct.Recover
#print axioms Oct.Recover.fork_vertex
#print axioms Oct.Recover.Shot.clip
