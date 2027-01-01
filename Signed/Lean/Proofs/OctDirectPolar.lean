import OctTriad

/-! Unordered uniqueness and range propagation for nonsmooth polar force triples. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Lattice
local notation "V" => (ℝ × ℝ)

theorem force_unique {x y z x' y' z' f g h g' h' : V}
    (a : Select.Unit x f) (b : Select.Unit y g) (c : Select.Unit z h)
    (d : f+g+h = 0) (a' : Select.Unit x' f) (b' : Select.Unit y' g')
    (c' : Select.Unit z' h') (d' : f+g'+h' = 0) :
    (g=g' ∧ h=h') ∨ (g=h' ∧ h=g') :=
  (Select.Tri.mk a b c d).force_rigid ⟨a',b',c',d'⟩

/-- A force on the dual boundary has a primal unit witness, allowed to vary by incidence. -/
structure PolarTriple (F : Fin 3 → V) : Prop where
  exposed : ∀ i, ∃ x, Select.Unit x (F i)
  sum : F 0 + F 1 + F 2 = 0

namespace PolarTriple
variable {F G : Fin 3 → V}

theorem of_units {X : Fin 3 → V} (units : ∀ i, Select.Unit (X i) (F i))
    (bal : ∑ i, F i = 0) : PolarTriple F := by
  refine ⟨fun i => ⟨_,units i⟩,?_⟩
  simpa [Fin.sum_univ_succ,add_assoc] using bal

theorem neg (h : PolarTriple F) : PolarTriple (-F) := by
  constructor
  · intro i
    obtain ⟨_,k⟩ := h.exposed i
    exact ⟨_,k.neg⟩
  simp only [Pi.neg_apply,← neg_add,h.sum,neg_zero]

theorem triangle (h : PolarTriple F) :
    ∃ x y z, Select.Tri x y z (F 0) (F 1) (F 2) := by
  obtain ⟨x,a⟩ := h.exposed 0
  obtain ⟨y,b⟩ := h.exposed 1
  obtain ⟨z,c⟩ := h.exposed 2
  exact ⟨x,y,z,a,b,c,h.sum⟩

theorem pivot (h : PolarTriple F) (i : Fin 3) :
    ∃ x y z g k, Select.Tri x y z (F i) g k ∧ Set.range F = {F i,g,k} := by
  obtain ⟨x,y,z,t⟩ := h.triangle
  have r : Set.range F = {F 0,F 1,F 2} := by
    ext a
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp
    rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩
  fin_cases i
  · exact ⟨_,_,_,_,_,t,r⟩
  · exact ⟨_,_,_,_,_,t.rotate,by rw [r];ext;simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto⟩
  exact ⟨_,_,_,_,_,t.rotate.rotate,by rw [r];ext;simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto⟩

theorem common (a : PolarTriple F) (b : PolarTriple G) {i j : Fin 3} (e : F i = G j) :
    Set.range F = Set.range G := by
  obtain ⟨_,_,_,g,k,s,r⟩ := a.pivot i
  obtain ⟨_,_,_,g',k',t,r'⟩ := b.pivot j
  rw [e] at s r
  rw [r,r']
  rcases s.force_rigid t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  ext; simp [or_comm]

theorem matching (a : PolarTriple F) (b : PolarTriple G)
    (meet : ∃ i j, F i = -G j) : Set.range G = Set.range (-F) := by
  obtain ⟨i,j,e⟩ := meet
  exact b.common a.neg (i:=j) (j:=i) (by rw [Pi.neg_apply,e,neg_neg])

theorem injective (a : PolarTriple F) : Function.Injective F := by
  obtain ⟨_,_,_,t⟩ := a.triangle
  have neq {x y z f g h : V} (r : Select.Tri x y z f g h) : f ≠ g := by
    intro e
    have k := r.narrow.2
    rw [e,r.snd.value] at k
    norm_num at k
  have p := neq t
  have q := neq t.rotate
  have w := neq t.rotate.rotate
  intro i j
  fin_cases i <;> fin_cases j <;> simp [p,q,w,p.symm,q.symm,w.symm]

end PolarTriple

theorem matching {F G : Fin 3 → V} (a : PolarTriple F) (b : PolarTriple G)
    (meet : ∃ i j, F i = G j) : Set.range F = Set.range G := by
  obtain ⟨_,_,e⟩ := meet
  exact a.common b e

end Oct.Direct

#print axioms Oct.Direct.force_unique
#print axioms Oct.Direct.matching
#print axioms Oct.Direct.PolarTriple.matching
#print axioms Oct.Direct.PolarTriple.injective
