import MotionAtlas

/-! The faces of the target mesh in the old boundary order. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked
namespace Oct.Motion.Mesh
variable {V : Type} [DecidableEq V] [Fintype V] {T U : Mesh V} {n : ℕ}
  {p : V → XY} {hp : Positive T.faces (placement p)} {o : T.Cycle}
  {a b c : V}

structure Room (o : T.Cycle) (U : Mesh V) where
  a : V
  b : V
  c : V
  ab : o.r a < o.r b
  bc : o.r b < o.r c
  mem : ({a,b,c}:Finset V) ∈ U.faces

namespace Room
variable (R : Room o U) (A : Atlas o n p hp U)

def face : Face U.faces := ⟨_,R.mem⟩
def panelSet := panel U.faces R.face
theorem ac : o.r R.a < o.r R.c := R.ab.trans R.bc
theorem triangle : U.Triangle R.face R.a R.b R.c :=
  ⟨rfl,fun e => R.ab.ne (congrArg o.r e),fun e => R.ac.ne (congrArg o.r e),
    fun e => R.bc.ne (congrArg o.r e)⟩

theorem link (u : a ∈ R.face.val) (v : b ∈ R.face.val) : U.shares a b := ⟨R.face,u,v⟩

def sector : o.Sector n p hp R.a R.b R.c :=
  let l := A.wall R.ab (R.link (by simp [face]) (by simp [face]))
  let r := A.wall R.bc (R.link (by simp [face]) (by simp [face]))
  let w := A.wall R.ac (R.link (by simp [face]) (by simp [face]))
  ⟨w,l,r,A.eqLen l w,A.eqLen r w⟩

def body := (R.sector A).K
def border := (R.sector A).E

theorem label (i : V) : T.atLabel i ∈ R.body A ↔ i ∈ R.face.val := by
  simp only [face,Finset.mem_insert,Finset.mem_singleton]
  refine ⟨(R.sector A).labels,?_⟩
  rintro (rfl|rfl|rfl)
  · exact (R.sector A).base_a
  · exact (R.sector A).apex_b
  · exact (R.sector A).base_c

theorem sorted {i j : V} (lt : o.r i < o.r j)
    (hi : i ∈ R.face.val) (hj : j ∈ R.face.val) :
    (i=R.a ∧ j=R.b) ∨ (i=R.a ∧ j=R.c) ∨ (i=R.b ∧ j=R.c) := by
  have a := R.ab
  have b := R.bc
  simp only [face,Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> first | tauto | omega

theorem border_of_wall {i j : V} (lt : o.r i < o.r j) (e : U.shares i j)
    (hi : i ∈ R.face.val) (hj : j ∈ R.face.val) {x : T.Pt} (z : (A.wall lt e).zero x) :
    x ∈ R.border A := by
  rcases R.sorted lt hi hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr (Or.inl z)
  · exact Or.inl z
  · exact Or.inr (Or.inr z)

theorem wall_of_border {x : T.Pt} (h : x ∈ R.border A) :
    ∃ i j, ∃ lt : o.r i < o.r j, ∃ e : U.shares i j, i ∈ R.face.val ∧ j ∈ R.face.val ∧
      (A.wall lt e).zero x := by
  rcases h with h|h|h
  · exact ⟨R.a,R.c,R.ac,A.shares (R.sector A).base,by simp [face],by simp [face],h⟩
  · exact ⟨R.a,R.b,R.ab,A.shares (R.sector A).left,by simp [face],by simp [face],h⟩
  · exact ⟨R.b,R.c,R.bc,A.shares (R.sector A).right,by simp [face],by simp [face],h⟩

theorem exists_face (o : T.Cycle) (f : Face U.faces) : ∃ R : Room o U, R.face = f := by
  obtain ⟨i,j,k,t⟩ := U.any_triangle f
  have ij := o.inj.ne t.ij
  have ik := o.inj.ne t.ik
  have jk := o.inj.ne t.jk
  have make (a b c : V) (e : f.val = {a,b,c}) (u : o.r a < o.r b) (v : o.r b < o.r c) :
      ∃ R : Room o U, R.face = f :=
    ⟨⟨a,b,c,u,v,e ▸ f.property⟩,Subtype.ext e.symm⟩
  have order : (o.r i < o.r j ∧ o.r j < o.r k) ∨ (o.r i < o.r k ∧ o.r k < o.r j) ∨
      (o.r j < o.r i ∧ o.r i < o.r k) ∨ (o.r j < o.r k ∧ o.r k < o.r i) ∨
      (o.r k < o.r i ∧ o.r i < o.r j) ∨ (o.r k < o.r j ∧ o.r j < o.r i) := by omega
  rcases order with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;>
    refine make _ _ _ ?_ u v <;> rw [t.eq] <;> ext <;>
      simp only [Finset.mem_insert,Finset.mem_singleton] <;> tauto

theorem face_inj : Function.Injective (fun r : Room o U => r.face) := by
  rintro ⟨a,b,c,ab,bc,m⟩ ⟨d,e,f,de,ef,k⟩ eq
  have set : ({a,b,c}:Finset V) = {d,e,f} := congrArg Subtype.val eq
  have hit (z : V) : z = a ∨ z = b ∨ z = c ↔ z = d ∨ z = e ∨ z = f := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      (show z ∈ ({a,b,c}:Finset V) ↔ z ∈ ({d,e,f}:Finset V) by rw [set])
  have x : a = d := by
    have j := (hit a).mp (by simp)
    have i := (hit d).mpr (by simp)
    grind
  have z : c = f := by
    have j := (hit c).mp (by simp)
    have i := (hit f).mpr (by simp)
    grind
  have y : b = e := by
    have i := (hit b).mp (by simp)
    grind
  subst d; subst e; subst f
  rfl

end Room
end Oct.Motion.Mesh
