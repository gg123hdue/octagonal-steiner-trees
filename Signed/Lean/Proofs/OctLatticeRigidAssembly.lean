import OctLatticeTribute

/-! An arbitrary displacement on the trivalent resolution of an assembly.
All six tips of each copy move with their common terminal junction.
Only shared terminals can acquire a nonzero auxiliary leaf. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Oct.Lattice.Assembly
noncomputable section
open Marked Finset Motion.PlaneLift Sector Model
open scoped Classical
namespace Joint

variable {s : Finset Plane} {P : List Block} {p : Block → Plane → V} {d : Plane → V}

structure Placement (s : Finset Plane) (P : List Block) (p : Block → Plane → V)
    (d : Plane → V) : Prop where
  end_eq : ∀ a ∈ P, ∀ x ∈ Six.terminals, p a x - original a x = d (a.place x)
  pinned : ∀ z ∈ s, (members P z).card ≠ 2 → d z = 0

/-- Total length of the block rods and the auxiliary terminal leaves. -/
def total (s : Finset Plane) (P : List Block) (p : Block → Plane → V)
    (d : Plane → V) : ℝ :=
  (∑ a ∈ P.toFinset, length (p a)) + ∑ z ∈ s, N (d z)

theorem originalLength (a : Block) : length (original a) = weight dist a.rods := by
  rw [← copies]
  have aux (L : List Rod) :
      (L.map (fun e => N (delta (original a) e))).sum =
        weight dist (L.map fun e => ((e.copy a).src,(e.copy a).dst)) := by
    induction L with
    | nil => simp [weight_nil]
    | cons e l ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,weight_cons,ih]
      congr 1
      rw [Plane.dist_def, N_sub_comm]
      rfl
  exact aux rods

theorem originalSum (h : Incidence s P) :
    ∑ a ∈ P.toFinset, length (original a) = steiner dist s := by
  have aux (L : List Block) : (L.map (fun a => length (original a))).sum =
      weight dist (L.flatMap Block.rods) := by
    induction L with
    | nil => simp [weight_nil]
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,List.flatMap_cons,weight_append,ih,originalLength]
  rw [List.sum_toFinset _ h.nodup,aux,h.optimal.2]

theorem standard (h : Incidence s P) :
    Placement s P original 0 ∧ total s P original 0 = steiner dist s := by
  refine ⟨⟨fun a _ x _ => by simp,fun _ _ _ => rfl⟩,?_⟩
  simp [total,originalSum h]

/-- The block slack after subtracting the work of its endpoints. -/
def slack (a : Block) (p : Block → Plane → V) : ℝ :=
  length (p a) - length (original a) - boundary a (fun x => p a x - original a x)

theorem slack_nonneg (a : Block) (p : Block → Plane → V) : 0 ≤ slack a p :=
  sub_nonneg.mpr (block_bound a _)

theorem assembly_bound (h : Incidence s P) (m : Placement s P p d) :
    steiner dist s + (∑ a ∈ P.toFinset, slack a p) +
      (1-u) * (∑ z ∈ s, N (d z)) ≤ total s P p d := by
  have summ : ∑ a ∈ P.toFinset, boundary a (fun x => p a x - original a x) =
      -(∑ z ∈ s, ∑ a ∈ P.toFinset, dot (tipLoad a z) (d z)) := by
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := List.mem_toFinset.mp ha
    exact boundary_sum h ha' _ d (m.end_eq a ha')
  have localbound : (∑ z ∈ s, ∑ a ∈ P.toFinset, dot (tipLoad a z) (d z)) ≤
      u * (∑ z ∈ s, N (d z)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun z hz => work_bound h (d z) (m.pinned z hz))
  simp only [slack,Finset.sum_sub_distrib,summ,originalSum h,total]
  linarith only [localbound]

/-- A minimum on this topology fixes every joint and every junction.
The functions outside these finite index sets play no role. -/
theorem assembly_rigid (h : Incidence s P) (m : Placement s P p d)
    (price : total s P p d ≤ steiner dist s) :
    (∀ z ∈ s, d z = 0) ∧
    ∀ a ∈ P, ∀ x, x ∈ Six.terminals ∨ x = J₀ ∨ x = J₁ ∨ x = J₂ ∨ x = J₃ →
      p a x = original a x := by
  have bound := assembly_bound h m
  have ns : 0 ≤ ∑ a ∈ P.toFinset, slack a p :=
    Finset.sum_nonneg (fun a _ => slack_nonneg a p)
  have nd : 0 ≤ ∑ z ∈ s, N (d z) := Finset.sum_nonneg (fun z _ => N_nonneg _)
  have pos : 0 < 1-u := by unfold u; linarith [r_hi]
  have zd : ∑ z ∈ s, N (d z) = 0 := by
    by_contra ne
    have t := mul_pos pos (lt_of_le_of_ne nd (Ne.symm ne))
    linarith only [t,price,bound,ns]
  rw [zd,mul_zero] at bound
  have zs : ∑ a ∈ P.toFinset, slack a p = 0 := by linarith only [ns,bound,price]
  have pin (z) (hz : z ∈ s) : d z = 0 :=
    (N_eq_zero_iff _).mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ s) => N_nonneg (d i))).mp zd z hz)
  refine ⟨pin,?_⟩
  intro a ha x hx
  have f (j) (hj : j ∈ Six.terminals) : p a j = original a j :=
    sub_eq_zero.mp ((m.end_eq a ha j hj).trans
      (pin _ (h.cover.member ha (mem_image_of_mem a.place hj))))
  rcases hx with t | jn
  · exact f x t
  have zero : slack a p = 0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b (_ : b ∈ P.toFinset) => slack_nonneg b p)).mp zs a (List.mem_toFinset.mpr ha)
  have w : boundary a (fun x => p a x - original a x) = 0 := by
    rw [boundary_sum h ha _ d (m.end_eq a ha)]
    apply neg_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro z hz
    simp [pin z hz,dot]
  rw [slack,w,sub_zero] at zero
  exact rigid_junction a (p a) f (sub_eq_zero.mp zero) jn

end Joint
end
end Oct.Lattice.Assembly

#print axioms Oct.Lattice.Assembly.Joint.standard
#print axioms Oct.Lattice.Assembly.Joint.assembly_bound
#print axioms Oct.Lattice.Assembly.Joint.assembly_rigid
