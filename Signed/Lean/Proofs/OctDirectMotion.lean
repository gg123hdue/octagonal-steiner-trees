import OctDirectEdges
import OctPaint

/-! Linear variations keeping the original leaves fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Arbor.Skeleton
open Oct.Lattice Oct.Direct Oct.Select Finset
open scoped Classical
variable {M J : Type} (t : Skeleton M J)
local notation "V" => (ℝ × ℝ)

def off (m : J → V) : (M ⊕ J) → V := Sum.elim (fun _ => 0) m

def tailOff (m : J → V) (e : M ⊕ J) : V :=
  (t.out.symm e).elim 0 (fun v => m v.1)

def motions : (J → V) →ₗ[ℝ] ((M ⊕ J) → V) where
  toFun m e := off m e - t.tailOff m e
  map_add' := by
    intro m n; funext e
    change off (m+n) e - t.tailOff (m+n) e = (off m e - t.tailOff m e)+(off n e - t.tailOff n e)
    have a : off (m+n) e = off m e+off n e := by cases e <;>simp [off]
    have b : t.tailOff (m+n) e = t.tailOff m e+t.tailOff n e := by
      unfold tailOff; cases t.out.symm e <;>simp
    rw [a,b,add_sub_add_comm]
  map_smul' := by
    intro c m; funext e
    change off (c • m) e - t.tailOff (c • m) e = c • (off m e - t.tailOff m e)
    have a : off (c • m) e = c • off m e := by cases e <;>simp [off]
    have b : t.tailOff (c • m) e = c • t.tailOff m e := by
      unfold tailOff;cases t.out.symm e <;>simp
    rw [a,b,smul_sub]

def nudge (j : J) (a : V) : (M ⊕ J) → V :=
  atEdge (.inr j) a - atEdge (t.child j false) a - atEdge (t.child j true) a

theorem nudge_in (j : J) (a : V) : t.nudge j a ∈ LinearMap.range t.motions := by
  refine ⟨atEdge j a,?_⟩
  funext e
  have off_eq : off (M:=M) (atEdge j a) e = atEdge (.inr j) a e := by
    cases e <;> simp [off,atEdge]
  change off (atEdge j a) e - t.tailOff (atEdge j a) e = _
  rw [off_eq,nudge,Pi.sub_apply,Pi.sub_apply,sub_sub]
  apply congrArg (_ - ·)
  obtain ⟨v,rfl⟩ := t.out.surjective e
  rcases v with _|⟨k,b⟩
  · simp [tailOff,atEdge,child]
  cases b <;> simp [tailOff,atEdge,child]

variable [Fintype M] [Fintype J]

def pairing (f z : M ⊕ J → V) := ∑ e, dot (f e) (z e)

theorem edge_pair (f : M ⊕ J → V) (i : M ⊕ J) (x : V) :
    pairing f (atEdge i x) = dot (f i) x := by
  have val (j : M ⊕ J) : dot (f j) (atEdge i x j) =
      if j=i then dot (f j) x else 0 := by
    by_cases h : j = i <;> simp [atEdge,h,dot]
  simp [pairing,val]

theorem pairing_sub (f y z : M ⊕ J → V) :
    pairing f (y-z) = pairing f y - pairing f z := by
  simp only [pairing,Pi.sub_apply,dot_sub,Finset.sum_sub_distrib]

theorem balance (f : M ⊕ J → V)
    (zero : ∀ v ∈ LinearMap.range t.motions, ∑ i, dot (f i) (v i) = 0) (j : J) :
    -f (.inr j) + f (t.child j false) + f (t.child j true) = 0 := by
  have aux (a : V) : pairing f (t.nudge j a) = 0 := zero _ (t.nudge_in j a)
  have x := aux (1,0)
  have y := aux (0,1)
  simp only [nudge,pairing_sub,edge_pair] at x y
  simp [dot] at x y
  ext <;> simp <;> linarith

/-- Every strictly positive fixed-topology minimizer carries
a balanced dual unit triangle at each junction. -/
theorem tree_forces {z D : M ⊕ J → V} {l : M ⊕ J → ℝ}
    (minim : ∀ m, mass z ≤ mass (z + t.motions m))
    (ray : ∀ e, z e = l e • D e) (positive : ∀ e, 0 < l e)
    (unit : ∀ e, N (D e) = 1) :
    ∃ f : M ⊕ J → V, (∀ e, Select.Unit (D e) (f e)) ∧
      ∀ j, Select.Tri (-D (.inr j)) (D (t.child j false)) (D (t.child j true))
        (-f (.inr j)) (f (t.child j false)) (f (t.child j true)) := by
  obtain ⟨f,exp,zro⟩ := equilibrium z (LinearMap.range t.motions) (by
    rintro _ ⟨m,rfl⟩;exact minim m)
  have law (i) : Select.Unit (D i) (f i) := by
    obtain ⟨pol,eq⟩ := exp i
    refine ⟨unit i,pol,?_⟩
    rw [ray,N_smul,abs_of_pos (positive _),unit] at eq
    have lin : dot (f i) (l i • D i) = l i * dot (f i) (D i) := by simp [dot];ring
    rw [lin] at eq
    exact mul_left_cancel₀ (positive _).ne' eq
  exact ⟨f,law,fun j => ⟨(law _).neg,law _,law _,t.balance f zro j⟩⟩

end Oct.Arbor.Skeleton

#print axioms Oct.Arbor.Skeleton.tree_forces
