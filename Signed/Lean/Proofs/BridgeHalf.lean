import BridgeGeometry
/- The common pressure and entire star table are transported under the
same central half-turn as the corresponding subtree bases. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

def antipodal (a : Idx) : Idx := ⟨-a.a,-a.b⟩
theorem antipodal_sub (a b : Idx) :
    (antipodal a).sub (antipodal b) = b.sub a := by
  simp [antipodal,Idx.sub];grind
theorem antipodal_adj {a b : Idx} (h : Adjacent a b) :
    Adjacent (antipodal a) (antipodal b) := by
  unfold Adjacent;rw [antipodal_sub];exact signed_step h false

def Mesh.half (M : Mesh r) : Mesh r :=
  { M with
    label := fun i => antipodal (M.label i)
    spoke := fun i j h => antipodal_adj (M.spoke i j h)
    face := by
      intro i a b s
      obtain ⟨adj,h⟩ := M.face i a b s
      refine ⟨antipodal_adj adj,?_⟩
      rw [antipodal_sub,antipodal_sub]
      simp only [wedge,Idx.sub] at h ⊢
      grind }

theorem Mesh.halfCode (M : Mesh r) (i j : Nat) :
    M.half.code i j = M.code j i := by
  unfold Mesh.code Mesh.half;rw [antipodal_sub]

theorem Mesh.halfPull (M : Mesh r) (k i j : Nat) :
    M.half.pull k i j = M.pull k j i := by
  rw [Mesh.pull,Mesh.pull,M.halfCode,M.symm j i]
  rfl

theorem Mesh.halfSum (M : Mesh r) (k i : Nat) (xs : List Nat)
    (ok : ∀ j∈xs, j∈M.star i) : M.half.sum k i xs = (M.sum k i xs).rev := by
  induction xs with
  | nil => apply Pt.eq <;> simp [origin,Mesh.sum,Pt.rev] <;> grind
  | cons x xs ih =>
    have rev := M.pull_rev (i:=i) (j:=x) (ok x (by simp)) k
    rw [Mesh.sum,Mesh.sum,M.halfPull,rev,ih (by intro j h;exact ok j (by simp [h]))]
    apply Pt.eq <;> simp [Pt.plus,Pt.rev] <;> grind

theorem halfSweep {j : Nat} (hj : j<6) (n : Nat) :
    sweep (reverseSide j) n = sweep j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have e : width (reverseSide j)=width j ∧
        (reverseSide j+1)%6=reverseSide ((j+1)%6) := by
      have u : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
      rcases u with u|u|u|u|u|u <;> subst j <;> decide +kernel
    rw [sweep,sweep,e.1,e.2,ih (by omega)]

theorem opposite_dir {d : Nat} (h : d∈[0,2,3,4,6,7]) (r t : R) :
    reverseDir d∈[0,2,3,4,6,7] ∧ support r t (reverseDir d)=(support r t d).rev := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with v|v|v|v|v|v <;> subst d <;>
    refine ⟨by decide +kernel,?_⟩ <;>
    apply Pt.eq <;> simp [support,reverseDir,Pt.rev,Pt.plus] <;> grind

namespace Geometry
variable {k : Nat} (G : Geometry r t k)
theorem halfFan {i : Nat} (lo : 1≤i) (hi : i≤G.M.m) :
    sweep (G.M.half.code i (nextAt G.M.m i)) ((G.middle i).length+1) = G.fan i := by
  have h : nextAt G.M.m i ∈ G.M.star i := by rw [G.shape i lo hi];simp
  rw [G.M.halfCode,G.M.reverse h,halfSweep (G.M.range _ _)]
  rfl

def half : Geometry r t k where
  M := G.M.half
  dir := fun i => reverseDir (G.dir i)
  front := G.front
  middle := G.middle
  shape := G.shape
  directions := fun i lo hi => (opposite_dir (G.directions i lo hi) r t).1
  ray := by
    intro i lo hi
    have h : nextAt G.M.m i ∈ G.M.star i := by rw [G.shape i lo hi];simp
    change (G.front i+sect k (G.M.half.code i (nextAt G.M.m i))+1)%8=_
    rw [G.M.halfCode,G.M.opposite h k,←G.ray i lo hi]
    unfold reverseDir;omega
  inside := by
    intro i lo hi
    change G.front i < sweep (G.M.half.code i (nextAt G.M.m i)) ((G.middle i).length+1)
    rw [G.halfFan lo hi];exact G.inside i lo hi
  balance := by
    intro i lo hi
    change G.M.half.sum k i (G.M.star i)=_
    rw [G.M.halfSum _ _ _ (by intro _ h;exact h),G.balance i lo hi,
      (opposite_dir (G.directions i lo hi) r t).2]
    apply Pt.eq <;>simp only [Pt.rev,Pt.scale] <;>grind

theorem halfAngle {i : Nat} (lo : 1≤i) (hi : i<G.M.m) :
    G.half.angle i=G.angle i := by
  change 1+G.front i+(sweep (G.M.half.code (i+1) (nextAt G.M.m (i+1)))
    ((G.middle (i+1)).length+1)-G.front (i+1)-1)=_
  rw [G.halfFan (by omega) hi]
  rfl
end Geometry

end Oct.Bridge
