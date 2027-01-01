import BridgeGuardRank
import MotionPatch
/-! The positive source and the comparison parabola can be given one coherent orientation. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace Oct.Bridge.Rooted.Guarded
open Oct.Lattice Oct.Marked Oct.Motion
open Oct.Lattice.Wind hiding count
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {A : Motion.Mesh V} {p : V → XY}

def matchArea (p q : V → XY) (i j k : V) : Prop :=
  0 < area (p i) (p j) (p k) * area (q i) (q j) (q k)

variable {q : V → XY} {i j k : V}

omit [DecidableEq V] [Fintype V] in
theorem matchArea.rotate (h : matchArea p q i j k) : matchArea p q j k i := by
  unfold matchArea
  rw [area_rot (p i),area_rot (q i)]
  exact h

omit [DecidableEq V] [Fintype V] in
theorem matchArea.swap (h : matchArea p q i j k) : matchArea p q j i k := by
  unfold matchArea
  rw [area_swap (p i),area_swap (q i),neg_mul_neg]
  exact h

def Agreement (p q : V → XY) (b : Finset V) :=
  ∀ i j k, b = {i,j,k} → matchArea p q i j k

omit [Fintype V] in
theorem agree {a : Finset V} (card : a.card = 3) (eq : a = {i,j,k}) (s : matchArea p q i j k) :
    Agreement p q a := by
  intro x y z h
  obtain ⟨r,m,n⟩ := three_distinct card h
  have e : ({x,y,z} : Finset V) ⊆ {i,j,k} := (h.symm.trans eq).subset
  have hx := e (show x ∈ ({x,y,z} : Finset V) by simp)
  have hy := e (show y ∈ ({x,y,z} : Finset V) by simp)
  have hz := e (show z ∈ ({x,y,z} : Finset V) by simp)
  simp only [mem_insert,mem_singleton] at hx hy hz
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl <;>
    first | contradiction | exact s | exact s.rotate | exact s.rotate.rotate |
      exact s.swap | exact s.rotate.swap | exact s.rotate.rotate.swap

omit [Fintype V] in
theorem onward (hp : Positive A.faces (Motion.Mesh.placement p))
    (hq : Positive A.faces (Motion.Mesh.placement q)) (a : Finset V) (ha : a ∈ A.faces)
    (b : Finset V) (hb : b ∈ A.faces) (h : Agreement p q a) : Agreement p q b := by
  refine Motion.propagate A.polygon (Agreement p q) ?_ a ha b hb h
  intro f hf g hg e he a b h
  by_cases same : f = g
  · exact same ▸ h
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp he
  obtain ⟨k,x⟩ := A.complete_triangle (f:=⟨f,hf⟩) ij (a (by simp)) (a (by simp))
  obtain ⟨l,y⟩ := A.complete_triangle (f:=⟨g,hg⟩) ij (b (by simp)) (b (by simp))
  have ne : (⟨f,hf⟩ : Face A.faces) ≠ ⟨g,hg⟩ := fun t => same (congrArg Subtype.val t)
  have u := A.area_sign p hp ne x y
  have v := A.area_sign q hq ne x y
  have z := mul_pos_of_neg_of_neg u v
  rw [mul_mul_mul_comm] at z
  exact agree (A.polygon.card _ hg) y.eq (pos_of_mul_pos_right z (h i j k x.eq).le)

theorem choose_cycle (c : A.Cycle) (hp : Positive A.faces (Motion.Mesh.placement p)) :
    ∃ d : A.Cycle, (d=c ∨ d=backwards c) ∧
      ∀ a ∈ A.faces, Agreement p (target d) a := by
  obtain ⟨x⟩ := A.polygon.inhabited
  obtain ⟨a,ha,_⟩ := x.property
  obtain ⟨i,j,k,tri⟩ := A.any_triangle ⟨a,ha⟩
  obtain ⟨i,j,k,eq,ij,jk,ik,pos⟩ :
      ∃ i j k, a = {i,j,k} ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ 0 < area (p i) (p j) (p k) := by
    rcases lt_or_gt_of_ne (A.area_ne p hp tri) with h|h
    · exact ⟨j,i,k,by rw [insert_comm];exact tri.eq,tri.ij.symm,tri.ik,tri.jk,
        by rw [area_swap];exact neg_pos.mpr h⟩
    exact ⟨i,j,k,tri.eq,tri.ij,tri.jk,tri.ik,h⟩
  obtain ⟨d,id,o⟩ : ∃ d : A.Cycle, (d=c ∨ d=backwards c) ∧ Around (d.r i) (d.r j) (d.r k) := by
    by_cases s : Around (c.r i) (c.r j) (c.r k)
    · exact ⟨c,.inl rfl,s⟩
    refine ⟨backwards c,.inr rfl,(opposite c i j k).mpr ?_⟩
    have x := c.inj.ne ij
    have y := c.inj.ne jk
    have z := c.inj.ne ik
    unfold Around at s ⊢
    omega
  refine ⟨d,id,fun b hb => onward hp (target_positive d) a ha b hb ?_⟩
  exact agree (A.polygon.card _ ha) eq (mul_pos pos (ccw_of_around o))

abbrev Fits (A : Motion.Mesh V) (p : V → XY) (d : A.Cycle) := Wind.Gauge A.faces p (target d)

theorem choice (c : A.Cycle) (hp : Positive A.faces (Motion.Mesh.placement p)) :
    ∃ d : A.Cycle, (d=c ∨ d=backwards c) ∧ Nonempty (Fits A p d) := by
  obtain ⟨d,id,good⟩ := choose_cycle c hp
  have tri (i j k : V) (u : 0 < area (p i) (p j) (p k))
      (v : 0 < area (target d i) (target d j) (target d k)) :
      ∃ f : Wind.Map, Wind.Linear f ∧ ({i,j,k} ∈ A.faces → Fitted p (target d) {i,j,k} f) :=
    ⟨_,affine_linear (a:=p j-p i) (b:=p k-p i)
      (c:=target d j-target d i) (d:=target d k-target d i) u v,
      fun _ => triangle_map (p:=p) (q:=target d) (i:=i) (j:=j) (k:=k) u v⟩
  have frames (a : Finset V) :
      ∃ f : Wind.Map, Wind.Linear f ∧ (a ∈ A.faces → Fitted p (target d) a f) := by
    by_cases ha : a ∈ A.faces
    · obtain ⟨i,j,k,t⟩ := A.any_triangle ⟨a,ha⟩
      have s : 0 < area (p i) (p j) (p k) *
          area (target d i) (target d j) (target d k) := good a ha _ _ _ t.eq
      have eq : a = {i,j,k} := t.eq
      rw [eq]
      rcases mul_pos_iff.mp s with ⟨u,v⟩|⟨u,v⟩
      · exact tri i j k u v
      rw [insert_comm]
      exact tri j i k
        (show 0 < area (p j) (p i) (p k) by rw [area_swap];exact neg_pos.mpr u)
        (show 0 < area (target d j) (target d i) (target d k) by rw [area_swap];exact neg_pos.mpr v)
    exact ⟨⟨_root_.id,fun _ => rfl,fun _ _ => Iff.rfl⟩,
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun h => (ha h).elim⟩
  choose f fl hf using frames
  obtain ⟨α,g⟩ := align A.polygon p f
  exact ⟨d,id,⟨⟨f,α,hf,fl,g⟩⟩⟩

end Oct.Bridge.Rooted.Guarded
