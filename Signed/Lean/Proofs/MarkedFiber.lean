import MarkedFold
import MarkedBendStep

/-!
Fibres of contraction of a boundary zero edge. If two different original
points have the same merged coefficients, they both lie on the collapsed
boundary face. Their distance was already zero. In particular no distant
developed coincidence is mistaken for a new gluing.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset

variable {V : Type*} [DecidableEq V] {D L R : Complex V} {p : V → Plane} {i j v : V}

structure Weld (D : Complex V) (p : V → Plane) (i j v : V) (L R : Complex V) : Prop where
  disk : Polygon D
  fork : Fork D i j v L R
  zero : p i=p j

namespace Weld

theorem face (h : Weld D p i j v L R) : tri i j v ∈ D := by
  rw [h.fork.cover];simp

theorem ne (h : Weld D p i j v L R) : i ≠ j ∧ i ≠ v ∧ j ≠ v :=
  three_distinct (i:=i) (j:=j) (k:=v) (h.disk.card _ h.face) rfl

theorem swap (h : Weld D p i j v L R) : Weld D p j i v R L :=
  ⟨h.disk,h.fork.swap,h.zero.symm⟩

theorem carrier (h : Weld D p i j v L R) {x : Point D} (xi : x.val i ≠ 0)
    {k : V} (kj : k≠j) (nz : x.val k ≠ 0) : k ∈ vertices (arm {i,v} L) := by
  obtain ⟨a,ha,hx⟩ := x.property
  have ia : i ∈ a := by_contra fun hn => xi (hx.2.1 _ hn)
  have ka : k ∈ a := by_contra fun hn => nz (hx.2.1 _ hn)
  rw [h.fork.cover,mem_insert,mem_union] at ha
  rcases ha with rfl|l|r
  · apply h.fork.left.edge
    simp only [tri,mem_insert,mem_singleton] at ka ⊢
    grind
  · rw [h.fork.left.support]
    exact mem_union_right _ (in_vertices l ka)
  · have non := h.fork.swap.miss h.ne.2.1
    rw [h.fork.right.support] at non
    exact (non (mem_union_right _ (in_vertices r ia))).elim

theorem local_face (h : Weld D p i j v L R) {x y : Point D}
    (xi : x.val i ≠ 0) (yj : y.val j ≠ 0)
    (off : ∀ k, k≠i → k≠j → x.val k=y.val k) :
    x.val ∈ simplex (tri i j v) := by
  apply shrink_simplex (in_vertices h.face) (simplex_point x)
  intro k hk
  simp only [tri,mem_insert,mem_singleton,not_or] at hk
  by_contra nz
  have xy := off k hk.1 hk.2.1
  have left := h.carrier xi hk.2.1 nz
  have right := h.swap.carrier yj hk.1 (xy ▸ nz)
  have eq := mem_inter.mpr ⟨left,right⟩
  rw [h.fork.joint] at eq
  exact hk.2.2 (mem_singleton.mp eq)

theorem together (h : Weld D p i j v L R) {x y : Point D}
    (eq : fusePoint D h.ne.1 x = fusePoint D h.ne.1 y) :
    x=y ∨ (x.val ∈ simplex (tri i j v) ∧ y.val ∈ simplex (tri i j v)) := by
  have coords : fuseW i j x.val = fuseW i j y.val := congrArg Subtype.val eq
  have sum : x.val i + x.val j = y.val i + y.val j := by
    simpa [fuseW,h.ne.1] using congrFun coords i
  have off (k : V) (ki : k ≠ i) (kj : k ≠ j) : x.val k=y.val k := by
    simpa [fuseW,ki,kj] using congrFun coords k
  have back (k : V) (kj : k ≠ j) (ki : k ≠ i) : y.val k=x.val k := (off k ki kj).symm
  rcases lt_trichotomy (x.val i) (y.val i) with lt|same|gt
  · have yi : y.val i ≠ 0 := ne_of_gt ((simplex_point x).1 i |>.trans_lt lt)
    have xj : x.val j ≠ 0 := by linarith [(simplex_point y).1 j]
    have b := h.swap.local_face xj yi (fun k kj ki => off k ki kj)
    rw [tri_switch] at b
    exact Or.inr ⟨b,h.local_face yi xj (fun k ki kj => back k kj ki)⟩
  · left
    apply Subtype.ext
    funext k
    by_cases ki : k=i
    · rw [ki,same]
    by_cases kj : k=j
    · rw [kj];linarith
    exact off k ki kj
  · have xi : x.val i ≠ 0 := ne_of_gt ((simplex_point y).1 i |>.trans_lt gt)
    have yj : y.val j ≠ 0 := by linarith [(simplex_point x).1 j]
    have b := h.swap.local_face yj xi back
    rw [tri_switch] at b
    exact Or.inr ⟨h.local_face xi yj off,b⟩

theorem zero_link {E : Type*} [PseudoMetricSpace E] (h : Weld D p i j v L R)
    (f : Plane → E) {x y : Point D} (eq : fusePoint D h.ne.1 x = fusePoint D h.ne.1 y) :
    ∃ l, Route (panel D) (f ∘ develop D p) x y l 0 := by
  have dev : develop D p x = develop D p y := by
    rw [← fuse_dev h.ne.1 h.zero x,eq,fuse_dev h.ne.1 h.zero]
  rcases h.together eq with rfl|⟨hx,hy⟩
  · exact ⟨[],.nil x⟩
  · have r := Route.one (face:=panel D) (dev:=f ∘ develop D p)
      (x:=x) (y:=y) ⟨_,h.face⟩ hx hy
    simp only [Function.comp_apply,dev,dist_self] at r
    exact ⟨_,r⟩

end Weld
end Oct.Marked
