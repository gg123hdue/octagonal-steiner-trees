import MotionGuard
import MotionBary
import MotionBarycentric

/-! The link at a fixed label. The ordering can be read in either
direction. A spoke lying strictly between two neighbours cannot be
exposed, and no incident triangle can skip another spoke. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V} {z : V}

structure Order (T : Mesh V) (z : V) where
  r : V → ℕ
  one : Function.Injective r
  bound : ∀ i, r i ≤ Fintype.card V
  barrier : ∀ {h i j : V}, T.shares z h → T.shares i j → i ≠ z → j ≠ z →
    r i < r h → r h < r j → False
  inside : ∀ {h i j : V}, i ≠ z → h ≠ z → j ≠ z → r i < r h → r h < r j →
    ¬ Number.Side T.faces z h

theorem order_exists (T : Mesh V) (z : V) : Nonempty (Order T z) := by
  obtain ⟨c,root,ex⟩ := T.cycle_from z
  refine ⟨c.r,c.inj,fun i => (c.bound i).le,?_,?_⟩
  · intro h i j edge path iz _ a b
    have ne := c.inj.ne iz
    exact c.nc z i h j edge path (by omega) a b
  · intro h i j iz hz _ a b side
    have u := (ex _ _ hz.symm).mp side
    have ne := c.inj.ne iz
    have up := c.bound j
    unfold Number.Near at u
    omega

namespace Order
variable (o : Order T z)

def rev : Order T z where
  r i := Fintype.card V - o.r i
  one := by
    intro i j e
    apply o.one
    have := o.bound i
    have := o.bound j
    dsimp only at e
    omega
  bound _ := Nat.sub_le _ _
  barrier := by
    intro h i j edge path iz jz a b
    exact o.barrier edge (Mesh.swap_share path) jz iz (by omega) (by omega)
  inside := by
    intro h i j iz hz jz a b
    exact o.inside jz hz iz (by omega) (by omega)

structure Panel where
  f : Face T.faces
  a : V
  b : V
  tri : T.Triangle f z a b
  lt : o.r a < o.r b

variable {o} (F : o.Panel)

theorem panel_exists (o : Order T z) {f : Face T.faces} (h : z ∈ f.val) :
    ∃ F : o.Panel, F.f = f := by
  obtain ⟨a,ha,az⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({z} : Finset V)) (t := f.val) (by rw [T.polygon.card _ f.property]; simp)
  have za : z ≠ a := Ne.symm (by simpa using az)
  obtain ⟨b,zb,ab,e⟩ := Mesh.third_vertex h ha za
  rcases lt_or_gt_of_ne (o.one.ne ab) with u|v
  · exact ⟨⟨f,a,b,⟨e,za,zb,ab⟩,u⟩,rfl⟩
  · exact ⟨⟨f,b,a,⟨e.trans (by ext; simp [or_comm]),zb,za,ab.symm⟩,v⟩,rfl⟩


namespace Panel

theorem centre : z ∈ F.f.val := by simp [F.tri.eq]
theorem first : F.a ∈ F.f.val := by simp [F.tri.eq]
theorem last : F.b ∈ F.f.val := by simp [F.tri.eq]
theorem starts : T.shares z F.a := ⟨F.f,F.centre,F.first⟩
theorem ends : T.shares z F.b := ⟨F.f,F.centre,F.last⟩

theorem skip {h : V} (edge : T.shares z h) (e : o.r F.a < o.r h)
    (f : o.r h < o.r F.b) : False :=
  o.barrier edge ⟨F.f,F.first,F.last⟩ F.tri.ij.symm F.tri.ik.symm e f

variable (G : o.Panel)

theorem farther (e : o.r F.b < o.r G.b) : o.r F.b ≤ o.r G.a :=
  le_of_not_gt fun bad => G.skip F.ends bad e

theorem same (e : o.r F.b = o.r G.b) : F.f = G.f := by
  have eq : o.r F.a = o.r G.a := by
    apply le_antisymm
    · exact le_of_not_gt fun bad => G.skip F.starts bad (F.lt.trans_eq e)
    · exact le_of_not_gt fun bad => F.skip G.starts bad (G.lt.trans_eq e.symm)
  apply Subtype.ext
  rw [F.tri.eq,G.tri.eq,o.one eq,o.one e]

theorem previous (e : o.r F.b < o.r G.b) :
    ∃ H : o.Panel, H.b = G.a ∧ o.r F.b ≤ o.r H.b := by
  have sub := F.farther G e
  have ns := o.inside F.tri.ij.symm G.tri.ij.symm G.tri.ik.symm
    (F.lt.trans_le sub) G.lt
  by_contra bad
  apply ns
  refine ⟨G.f.val,G.f.property,G.centre,G.first,?_⟩
  intro g hg gz ga
  obtain ⟨H,hH⟩ := panel_exists o (f:=⟨g,hg⟩) gz
  change G.a ∈ (⟨g,hg⟩ : Face T.faces).val at ga
  rw [← hH,H.tri.eq] at ga
  simp only [Finset.mem_insert,Finset.mem_singleton] at ga
  rcases ga with ez|ea|eb
  · exact (G.tri.ij ez.symm).elim
  · have eq : o.r H.b = o.r G.b := by
      have a := H.lt
      rw [← ea] at a
      exact le_antisymm (le_of_not_gt fun b => G.lt.not_ge
        ((G.farther H b).trans_eq (congrArg o.r ea.symm)))
        (le_of_not_gt fun b => a.not_ge (H.farther G b))
    exact congrArg Subtype.val (hH.symm.trans (H.same G eq))
  · exact False.elim (bad ⟨H,eb.symm,sub.trans_eq (congrArg o.r eb)⟩)

def rev : o.rev.Panel where
  f := F.f
  a := F.b
  b := F.a
  tri := ⟨F.tri.eq.trans (by ext; simp [or_comm]),F.tri.ik,F.tri.ij,F.tri.jk.symm⟩
  lt := by
    have := F.lt
    have := o.bound F.b
    simp only [Order.rev]
    omega

theorem next (e : o.r F.b < o.r G.b) : ∃ H : o.Panel, H.a = F.b := by
  have smaller : o.rev.r G.rev.b < o.rev.r F.rev.b := by
    have := F.lt.trans_le (F.farther G e)
    have := o.bound G.a
    simp only [Panel.rev,Order.rev]
    omega
  obtain ⟨L,el,_⟩ := G.rev.previous F.rev smaller
  have ord : o.r L.b < o.r L.a := by
    have := L.lt
    simp only [Order.rev] at this
    omega
  exact ⟨⟨L.f,L.b,L.a,⟨L.tri.eq.trans (by ext; simp [or_comm]),
    L.tri.ik,L.tri.ij,L.tri.jk.symm⟩,ord⟩,el⟩

end Panel
end Order
end Oct.Motion.Spoke
