import OctLatticeSupportJointFrame

/-! Linear lower bound for a displaced block and rigidity of its nine edge rays. -/

set_option autoImplicit false
namespace Oct.Lattice.Assembly
noncomputable section
open Marked Finset Motion.PlaneLift Sector Model
open scoped Classical

namespace Joint

/-- A placement is indexed by the original six tips and four junctions. -/
def delta (p : Plane → V) (e : Rod) := p e.dst - p e.src
def length (p : Plane → V) := (rods.map (fun e => N (delta p e))).sum
def work (a : Block) (p : Plane → V) :=
  (rods.map (fun e => dot (a.orient e.load) (delta p e))).sum
def boundary (a : Block) (p : Plane → V) :=
  - (tips.map (fun e => dot (a.orient e.load) (p e.src))).sum
def original (a : Block) (x : Plane) := (a.place x).pt

theorem equilibrium (a : Block) : a.orient vertical + a.orient southwest + a.orient southeast = 0 := by
  rw [← a.symmetry.add_eq,← a.symmetry.add_eq,balance,a.symmetry.zero_eq]

private theorem negative (a : Block) (x : V) : a.orient (-x) = -(a.orient x) := by
  rw [← zero_sub, a.symmetry.sub,a.symmetry.zero_eq,zero_sub]

theorem cancellation (a : Block) (p : Plane → V) : work a p = boundary a p := by
  have force : a.orient southeast = -(a.orient vertical + a.orient southwest) :=
    eq_neg_of_add_eq_zero_right (equilibrium a)
  have neg (f x : V) : dot (-f) x = -dot f x := by simp [dot];ring
  have add (f g x : V) : dot (f+g) x = dot f x + dot g x := by simp [dot];ring
  simp only [work,boundary,rods,tips,delta,List.cons_append,List.nil_append,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,negative,force,dot_sub,neg,add]
  ring

private theorem comparison (a : Block) (p : Plane → V) (L : List Rod) (incl : L ⊆ rods) :
    (L.map (fun e => dot (a.orient e.load) (delta p e))).sum ≤
      (L.map (fun e => N (delta p e))).sum ∧
    ((L.map (fun e => dot (a.orient e.load) (delta p e))).sum =
      (L.map (fun e => N (delta p e))).sum →
      ∀ e ∈ L, ∃ t : ℝ, 0 ≤ t ∧ delta p e = t • delta (original a) e) := by
  induction L with
  | nil => simp
  | cons e L ih =>
    obtain ⟨low,rigid⟩ := ih (fun _ h => incl (List.mem_cons_of_mem _ h))
    have m := calibrated a (incl (List.mem_cons_self ..))
    have b : dot (a.orient e.load) (delta p e) ≤ N (delta p e) := m.1.2 _
    simp only [List.map_cons,List.sum_cons]
    refine ⟨add_le_add b low,?_⟩
    intro eq x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact m.2 _ (by change dot (a.orient x.load) (delta p x) = _; linarith only [eq,low,b])
    exact rigid (by linarith only [eq,low,b]) x h

theorem linear_lower (a : Block) (p : Plane → V) : boundary a p ≤ length p := by
  rw [← cancellation]
  exact (comparison a p rods (fun _ t => t)).1

theorem ray_equality (a : Block) (p : Plane → V) (eq : boundary a p = length p) :
    ∀ e ∈ rods, ∃ t : ℝ, 0 ≤ t ∧ delta p e = t • delta (original a) e := by
  rw [← cancellation] at eq
  exact (comparison a p rods (fun _ t => t)).2 eq

theorem original_equality (a : Block) : boundary a (original a) = length (original a) := by
  rw [← cancellation,work,length]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  exact (calibrated a he).1.1

theorem perturbation (a : Block) (p : Plane → V) :
    length (original a) + boundary a (fun x => p x - original a x) ≤ length p ∧
    (length (original a) + boundary a (fun x => p x - original a x) = length p →
      ∀ e ∈ rods, ∃ t : ℝ, 0 ≤ t ∧ delta p e = t • delta (original a) e) := by
  have linear : boundary a (fun x => p x - original a x) =
      boundary a p - boundary a (original a) := by
    simp only [boundary,tips,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,dot_sub]
    ring
  rw [linear,original_equality,add_sub_cancel]
  exact ⟨linear_lower a p,ray_equality a p⟩

end Joint

theorem Block.Inward.actual {a : Block} {z : Plane} {f : V} (p : a.Inward z f) :
    ∃ y : Plane, (z,y) ∈ a.rods ∧ Joint.Exposes (y.pt-z.pt) f := by
  obtain ⟨e,m,rfl,rfl⟩ := p
  have t : e ∈ Joint.rods := List.mem_append_left _ m
  refine ⟨a.place e.dst,?_,Joint.calibrated a t⟩
  rw [← Joint.copies]
  exact List.mem_map.mpr ⟨e,t,rfl⟩

/-- The zero-length leaf bound is strict for every nonzero perturbation. -/
theorem Incidence.zero_leaf {s : Finset Plane} {P : List Block} {a b : Block}
    {z : Plane} {f g : V} (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) (za : z ∈ a.sites) (zb : z ∈ b.sites)
    (p : a.Inward z f) (k : b.Inward z g) (x : V) :
    dot (-(f+g)) x ≤ u*N x ∧ (dot (-(f+g)) x = N x ↔ x = 0) := by
  have m := h.joint_support ha hb ne za zb p k
  have neg : Joint.Inside (-(f+g)) := by simpa only [spin_four] using m.rotate 4
  refine ⟨neg x,fun eq => Classical.byContradiction fun bad => (neg.strictly bad).ne eq,?_⟩
  rintro rfl
  simp [dot]

end
end Oct.Lattice.Assembly

#print axioms Oct.Lattice.Assembly.Incidence.joint_support
#print axioms Oct.Lattice.Assembly.Block.inward_at
#print axioms Oct.Lattice.Assembly.Block.Inward.actual
#print axioms Oct.Lattice.Assembly.Incidence.zero_leaf
#print axioms Oct.Lattice.Assembly.Joint.calibrated
#print axioms Oct.Lattice.Assembly.Joint.perturbation
