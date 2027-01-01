import OctSymmetric
import OctLatticeGlobal

/-! Forces at the actual ends of a pure tree. The incident-edge
list and connectivity refer to edges, never to preselected forces. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Pressure
open Finset Oct.Lattice
variable {I J X H : Type*} [Fintype H] [DecidableEq X]

namespace Arms
def star (A : Arms X H) (x : X) : Finset H :=
  univ.filter fun e => x = A.src e ∨ x = A.dst e

def out (A : Arms X H) (x : X) (h : H → Vec) (e : H) : Vec :=
  if x = A.src e then h e else -h e

theorem incident (A : Arms X H) (h : H → Vec) (x : X)
    (ne : ∀ e, A.src e ≠ A.dst e) :
    ∑ e ∈ A.star x, A.out x h e = -(A.loads h x) := by
  simp only [star,sum_filter,loads,Finset.sum_apply, ←sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hs : x = A.src e
  · simp [hs, ne, out,flow_at]
  · by_cases hd : x = A.dst e
    · simp [out,flow_at,hd,(ne _).symm]
    · simp [flow_at, hs, hd]

omit [Fintype H] in
theorem out_supports (A : Arms X H) {h : H → Vec} {p : X → Vec}
    (hf : ∀ e, Supports (A.diff p e) (h e)) (x : X) (e : H) :
    Lattice.Supports (A.out x (A.diff p) e) (A.out x h e) := by
  have hh : Lattice.Supports (A.diff p e) (h e) := hf e
  unfold out
  split
  · exact hh
  · exact hh.neg

theorem reverse_at (A : Arms X H) {x y : X} {e : H}
    (hx : e ∈ A.star x) (hy : e ∈ A.star y) (ne : x ≠ y) (h : H → Vec) :
    A.out x h e = - A.out y h e := by
  have ha := (mem_filter.mp hx).2
  have hb := (mem_filter.mp hy).2
  unfold out
  split_ifs <;> grind

end Arms

variable [DecidableEq H]
structure Pure (A : Arms X H) (m : I → X) (p : X → Vec) (J : Type*) where
  root : J
  j : J → X
  alone : ∀ a i, m i ≠ j a
  ne : ∀ e, A.src e ≠ A.dst e
  edge : J → Fin 3 → H
  unique : ∀ a, Function.Injective (edge a)
  all : ∀ a, A.star (j a) = univ.image (edge a)
  sign : J → Bool
  ray : ∀ a k, ∃ l : ℝ, 0 < l ∧
    A.out (j a) (A.diff p) (edge a k) = l • signed (sign a) (pureRay k)
  tree : ∀ a, Relation.ReflTransGen
      (fun x y => j x ≠ j y ∧ ∃ i k, edge x i = edge y k) root a
  tip : I → J
  colour : I → Fin 3
  leaves : ∀ i, A.star (m i) = {edge (tip i) (colour i)}

namespace Pure
variable {A : Arms X H} {m : I → X} {p : X → Vec}
theorem edge_in (P : Pure A m p J) (a : J) (k : Fin 3) :
    P.edge a k ∈ A.star (P.j a) := by
  rw [P.all]
  exact mem_image_of_mem _ (mem_univ _)

theorem parameter (P : Pure A m p J) {f : H → Vec}
    (hf : ∀ e, Supports (A.diff p e) (f e))
    (hz : ∀ x, (∀ i, m i ≠ x) → A.loads f x = 0) :
    ∃! t, (q^2 ≤ t ∧ t ≤ q) ∧ ∀ a i, A.out (P.j a) f (P.edge a i) =
      signed (P.sign a) (force t i) := by
  apply global_parameter _ P.root P.sign
    (fun a i => A.out (P.j a) (A.diff p) (P.edge a i)) _ P.ray _
    (fun a i => A.out_supports hf _ _) P.tree
  · rintro a b ⟨ne,i,k,hik⟩
    have out (g : H → Vec) :
        A.out (P.j a) g (P.edge a i) = -A.out (P.j b) g (P.edge b k) := by
      rw [←hik]
      exact A.reverse_at (P.edge_in _ _) (hik.symm ▸ P.edge_in b k) ne g
    exact ⟨i,k,out _,out _⟩
  · intro a
    have h := A.incident f (P.j a) P.ne
    rw [hz _ (P.alone a),neg_zero,P.all, sum_image (P.unique a).injOn,
        Fin.sum_univ_three] at h
    exact h

def dir (P : Pure A m p J) (i : I) := direction (!(P.sign (P.tip i))) (P.colour i)

theorem pressure [Fintype I] [Fintype X] [DecidableEq I] (P : Pure A m p J)
    {D : I → I → ℝ} {b : ℝ} {g : I × I → Vec}
    (local_min : Local A m p D b) (c : Contact m p D g)
    (hm : Function.Injective m) (hg : ∀ i j, g (j,i) = -g (i,j))
    (hs : ∀ i j, D i j = D j i) (hb : 0 < b) (hcost : A.cost p = aim I b) :
    ∃ (t : ℝ) (y : I → I → ℝ), (q^2 ≤ t ∧ t ≤ q) ∧ Forest D b y ∧
      ∀ i, (Bridge.support r t (P.dir i)).val = ∑ j, y i j • g (i,j) := by
  obtain ⟨f,y,hf,hy,hu,hv⟩ := local_min.stresses c hm hg hs hb hcost
  obtain ⟨t,⟨ht,he⟩,_⟩ := P.parameter hf hu
  refine ⟨t,y,ht,hy, fun i => ?_⟩
  have h := A.incident f (m i) P.ne
  rw [P.leaves, sum_singleton,hv,neg_neg] at h
  rw [dir,force_direction,signed_flip,←he,←h]
  exact (A.reverse_at (by rw [P.leaves]; simp) (P.edge_in (P.tip i) (P.colour i))
      (P.alone (P.tip i) i) f).symm

end Pure
end Oct.Pressure
