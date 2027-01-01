import OctFillLimit
import OctBlockNamesTree

/-! A single tight pair in any leaf cut suffices, independently of the
joint position and the scales or orientations of the other blocks. -/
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


def SparseCut (s : Finset Plane) (A : Assembly.Matrix) (a : Block) (z : Plane) :=
  ∃ x y, ∀ v∈s, v≠z → ∀ w∈a.sites, w≠z →
    max (A v z) a.scale = dist v w → v=x ∧ w=y

private theorem leaf_free {m : ℕ} (p : Layout s A P) (d : Divide t s a.sites z)
    (pass : ∀ x∈s, ∀ y∈a.sites, max (A x z) (a.threshold z y) ≤ dist x y)
    (sp : SparseCut s A a z) (last : a.place p₅≠z) (slots : (P++[a]).length ≤ m) :
    Approx t (P++[a]) m := by
  have j := Layout.join d p (.one _) pass
  by_cases base : a.place p₀=z
  · subst z
    obtain ⟨y,w,single⟩ := sp
    by_cases e : w=a.place p₅
    · have solo : Lone s A a := by
        refine ⟨y,?_⟩
        intro x hx ne i hi nz meet
        obtain ⟨same,old⟩ := single _ hx ne _ (site a hi) (fun h => nz (a.inj h)) meet
        exact ⟨a.inj (old.trans e),same⟩
      rw [← d.cover] at j ⊢
      exact lone_pair p d.both.1 (project_test pass) j solo slots
    apply approx_of_fill (fillable j slots (.inl (host (b:=a) j (by simp) ?_)))
    intro x hx off
    have present := (d.either hx).resolve_right off
    have nz : x ≠ a.place p₀ := fun ex => off (ex.symm ▸ d.both.2)
    have key := site a (show p₅∈Model.six by simp [Model.six])
    have h := pass _ present _ key
    rw [Block.threshold,ite_eq_right last.symm] at h
    have room := lt_of_le_of_ne h (fun eq => e (single _ present nz _ key last eq).2.symm)
    rw [j.tracks _ hx _ (d.rc key)]
    change fuse s (a.place p₀) A a.threshold x (a.place p₅) < _
    have out : a.place p₅ ∉ s := by
      intro h'
      have found : a.place p₅ ∈ s∩a.sites := mem_inter.mpr ⟨h',key⟩
      exact last (mem_singleton.mp (d.joint ▸ found))
    rw [Assembly.fuse,ite_eq_left present,ite_eq_right out,Block.threshold,ite_eq_right last.symm]
    exact room
  apply approx_of_fill (fillable j slots (.inl ?_))
  obtain ⟨y,w,single⟩ := sp
  have free (v : Plane) (hv : a.place v ≠ z) (mv : v∈Model.six) (miss : w≠a.place v) :
      ∀ x∈t, x∉a.sites → level t x (a.place v) < dist x (a.place v) := by
    intro x hx off
    have present := (d.either hx).resolve_right off
    have nz : x ≠ z := fun ex => off (ex.symm ▸ d.both.2)
    have key := site a mv
    have h := pass _ present _ key
    rw [Block.threshold,ite_eq_right hv.symm] at h
    have room := lt_of_le_of_ne h (fun eq => miss (single _ present nz _ key hv eq).2.symm)
    rw [j.tracks _ hx _ (d.rc key)]
    change fuse s z A a.threshold x (a.place v) < _
    have out : a.place v ∉ s := by
      intro h'
      have found : a.place v ∈ s∩a.sites := mem_inter.mpr ⟨h',key⟩
      exact hv (mem_singleton.mp (d.joint ▸ found))
    rw [Assembly.fuse,ite_eq_left present,ite_eq_right out,Block.threshold,ite_eq_right hv.symm]
    exact room
  by_cases e : w=a.place p₅
  · have miss : w≠a.place p₀ := by
      intro eq
      have dead := a.inj (eq.symm.trans e)
      have charge := Model.d05
      rw [dead,dist_self] at charge;linarith [u_pos]
    have mark := site a (show p₀∈Model.six by simp [Model.six])
    apply wedge (d.rc mark) (neg_move.comp a.symmetry)
    intro x hx _ active
    have inside : x∈a.sites := by
      by_contra no
      exact (free _ base (by simp [Model.six]) miss x hx no).ne active.symm
    have flipped := inside
    rw [← a.opposite_sites] at flipped
    obtain ⟨i,hi,rfl⟩ := mem_image.mp flipped
    have a1 := model_wide (show i∈Model.six by rwa [check_terminals])
    refine ⟨a.scale • (p₅.pt-i.pt),?_,mul_nonneg a.pos.le a1.1,?_⟩
    · rw [← a.opposite_last]
      exact (a.opposite.symmetry.scalar a.scale _).trans (placed_diff a.opposite p₅ i).symm
    simp only [Prod.smul_snd,Prod.smul_fst,smul_eq_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left a1.2 a.pos.le
  exact host (b:=a) j (by simp) (free _ last (by simp [Model.six]) e)

theorem sparse_leaf {m : ℕ} (p : Layout s A P) (d : Divide t s a.sites z)
    (pass : ∀ x∈s, ∀ y∈a.sites, max (A x z) (a.threshold z y) ≤ dist x y)
    (sp : SparseCut s A a z) (slots : (P++[a]).length ≤ m) :
    Approx t (P++[a]) m := by
  by_cases e : a.place p₅=z
  · have flip : Divide t s a.opposite.sites z := by rw [a.opposite_sites];exact d
    have alt := leaf_free p flip (by rw [a.opposite_sites];exact pass)
      (by unfold SparseCut;rw [a.opposite_sites];exact sp)
      (by rw [a.opposite_last,← e];intro h;have t:=Model.d05;rw [a.inj h,dist_self] at t;linarith [u_pos])
      (show (P++[a.opposite]).length ≤ m by simpa using slots)
    have rev : part a.opposite=part a := Block.trace_eq_of_sites _ _ a.opposite_sites
    unfold Approx at alt ⊢
    rw [ink_append,ink_one,rev] at alt
    rw [ink_append,ink_one]
    exact alt
  exact leaf_free p d pass sp e slots

end Oct.Fill
#print axioms Oct.Fill.sparse_leaf
