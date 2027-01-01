import OctImageDecomposition
import OctLatticeDegree
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}


def go (x : Plane) (d : V) (l : ℝ) : Plane := ⟨x.pt + l • d⟩
theorem go_sub (x : Plane) (d : V) (l : ℝ) : (go x d l).pt - x.pt = l • d := by
  simp [go]
theorem go_eq (e : y.pt - x.pt = l • d) : y = go x d l := by
  apply Plane.ext;change y.pt = x.pt + l • d
  rw [← e,add_sub_cancel]
theorem go_back (x : Plane) (d : V) (l : ℝ) : go (go x d l) (-d) l = x := by
  symm;apply go_eq;rw [← neg_sub,go_sub,smul_neg]
theorem go_dist (x : Plane) (nd : N d = 1) (hl : 0 ≤ l) : dist (go x d l) x = l := by
  rw [Plane.dist_def,go_sub,N_smul,abs_of_nonneg hl,nd,mul_one]
theorem go_diff (x : Plane) (nd : N d = 1) (hl : 0 < l) : go x d l ≠ x :=
  dist_pos.mp (by rw [go_dist x nd hl.le];exact hl)

def Link (a : Block) (x y : Plane) := (x,y) ∈ a.rods ∨ (y,x) ∈ a.rods
def Shot (P : List Block) (x : Plane) (d : V) (l : ℝ) :=
  ∃ a ∈ P, Link a x (go x d l)
def Seen (P : List Block) (x : Plane) (d : V) :=
  ∃ e ∈ Images.rods P, x ∈ Plane.chords.join e.1 e.2 ∧
    ∃ l : ℝ, 0 < l ∧ go x d l ∈ Plane.chords.join e.1 e.2

theorem go_join (x : Plane) (d : V) (hl : 0 < l) (hk : 0 ≤ k) (le : k ≤ l) :
    go x d k ∈ Plane.chords.join x (go x d l) := by
  refine ⟨k/l,⟨div_nonneg hk hl.le,(div_le_one hl).mpr le⟩,?_⟩
  apply Plane.ext
  simp only [Plane.segmentMap,go_sub,smul_smul,div_mul_cancel₀ _ hl.ne']
  rfl

theorem reverse {x y z : Plane} (m : z ∈ Plane.chords.join x y) :
    z ∈ Plane.chords.join y x := by
  obtain ⟨u,⟨a,b⟩,rfl⟩ := m
  refine ⟨1-u,⟨by linarith,by linarith⟩,?_⟩
  apply Plane.ext
  simp only [Plane.segmentMap]
  module

theorem Link.member (m : Link a x y) (ha : a ∈ P) :
    ∃ e ∈ Images.rods P, Plane.chords.join x y = Plane.chords.join e.1 e.2 ∧
      ((e.1=x ∧ e.2=y) ∨ (e.1=y ∧ e.2=x)) := by
  rcases m with h|h
  · exact ⟨(x,y),List.mem_flatMap.mpr ⟨_,ha,h⟩,rfl,.inl ⟨rfl,rfl⟩⟩
  exact ⟨(y,x),List.mem_flatMap.mpr ⟨_,ha,h⟩,Set.Subset.antisymm (fun _ => reverse)
    (fun _ => reverse),.inr ⟨rfl,rfl⟩⟩

theorem Shot.seen (m : Shot P x d l) (hl : 0 < l) : Seen P x d := by
  obtain ⟨a,ha,u⟩ := m
  obtain ⟨e,me,same,_⟩ := u.member ha
  exact ⟨_,me,same ▸ Plane.chords.left _ _,l,hl,same ▸ Plane.chords.right _ _⟩

theorem Shot.transport (m : Shot P x d l) (hl : 0 < l) (nd : N d = 1)
    (inc : ink P ⊆ ink Q) : Seen Q x d := by
  obtain ⟨a,ha,u⟩ := m
  obtain ⟨e,me,same,_⟩ := u.member ha
  let F := (Images.rods Q).toFinset.filter (fun j => x ∉ Plane.chords.join j.1 j.2)
  let U := ⋃ j ∈ F, Plane.chords.join j.1 j.2
  have closed : IsClosed U := isClosed_biUnion_finset (fun _ _ => (Plane.chords.compact _ _).isClosed)
  have hx : x ∈ Uᶜ := by
    intro h
    obtain ⟨j,hj,t⟩ := Set.mem_iUnion₂.mp h
    exact (mem_filter.mp hj).2 t
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp closed.isOpen_compl _ hx
  let k := min l (r/2)
  have hk : 0 < k := lt_min hl (by linarith)
  have mem : go x d k ∈ ink P := ⟨_,me,by rw [← same];exact go_join _ _ hl hk.le (min_le_left ..)⟩
  obtain ⟨i,hi,w⟩ := inc mem
  refine ⟨i,hi,?_,k,hk,w⟩
  by_contra n
  have g : go x d k ∈ Metric.ball x r := by
    rw [Metric.mem_ball,go_dist x nd hk.le];exact (min_le_right _ _).trans_lt (by linarith)
  exact sub g (Set.mem_iUnion₂.mpr ⟨i,mem_filter.mpr ⟨List.mem_toFinset.mpr hi,n⟩,w⟩)

theorem join_dir (m : go x d l ∈ Plane.chords.join x y) (hl : 0 < l) (nd : N d = 1) :
    ∃ k, 0 < k ∧ y = go x d k := by
  obtain ⟨u,⟨lo,hi⟩,eq⟩ := m
  have r := congrArg (fun z : Plane => z.pt - x.pt) eq
  simp only [Plane.segmentMap,add_sub_cancel_left,go_sub] at r
  have nu : u ≠ 0 := by
    rintro rfl
    rw [zero_smul] at r
    exact go_diff x nd hl (by apply Plane.ext;simpa [go,r.symm])
  refine ⟨l/u,div_pos hl (lo.lt_of_ne nu.symm),go_eq ?_⟩
  rw [div_eq_inv_mul,mul_smul,← r,inv_smul_smul₀ nu]

def Vertex (P : List Block) (x : Plane) := ∃ e ∈ Images.rods P, x=e.1 ∨ x=e.2

theorem Vertex.endpoint (h : Layout s A P) (vx : Vertex P x)
    {e : Plane × Plane} (m : e ∈ Images.rods P) (inE : x ∈ Plane.chords.join e.1 e.2) :
    x = e.1 ∨ x = e.2 := by
  obtain ⟨j,hj,endpt⟩ := vx
  by_cases u : e = j
  · exact u.symm ▸ endpt
  exact (Direct.CutImage.contact (live h).least m hj u (positive m) (positive hj) inE
    (endpt.elim (fun e => e.symm ▸ Plane.chords.left _ _) (fun e => e.symm ▸ Plane.chords.right _ _))).1

theorem Seen.shot (h : Layout s A P) (vx : Vertex P x) (m : Seen P x d) (nd : N d = 1) :
    ∃ l, 0 < l ∧ Shot P x d l := by
  obtain ⟨e,he,xin,l,hl,m⟩ := m
  obtain ⟨b,hb,memb⟩ := List.mem_flatMap.mp he
  rcases vx.endpoint h he xin with hx|hx
  · rw [hx] at m
    obtain ⟨k,hk,eq⟩ := join_dir m hl nd
    rw [hx];exact ⟨k,hk,b,hb,.inl (by rw [← eq];exact memb)⟩
  rw [hx] at m
  obtain ⟨k,hk,eq⟩ := join_dir (reverse m) hl nd
  rw [hx];exact ⟨k,hk,b,hb,.inr (by rw [← eq];exact memb)⟩

end Oct.Recover
#print axioms Oct.Recover.Shot.transport
#print axioms Oct.Recover.Seen.shot
