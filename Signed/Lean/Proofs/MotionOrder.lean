import MotionNumber
import MotionEar

/-! Ear insertion gives a numbering with exactly the exposed sides
as cyclic neighbours and no interleaving mesh edges. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Motion.Number
open Oct.Marked

variable {V : Type} [DecidableEq V] {D : Complex V}

structure Circular (D : Complex V) where
  r : V → ℕ
  many : 3 ≤ (vertices D).card
  bound : ∀ x ∈ vertices D, r x < (vertices D).card
  inj : ∀ x ∈ vertices D, ∀ y ∈ vertices D, r x = r y → x = y
  contact : ∀ x ∈ vertices D, ∀ y ∈ vertices D, x ≠ y →
    (Side D x y ↔ Near (vertices D).card (r x) (r y))
  planar : ∀ i j k l, Edge D i k → Edge D j l →
    r i < r j → r j < r k → r k < r l → False

def first {a : Finset V} (ha : a.card = 3) : Circular {a} := by
  let q := Fintype.equivFin ↥a
  let r : V → ℕ := fun i => if h : i ∈ a then (q ⟨i,h⟩).val else 0
  have vert : vertices ({a}:Complex V) = a := by simp [vertices]
  have bound : ∀ x ∈ vertices ({a}:Complex V), r x < 3 := by
    intro x h
    rw [vert] at h
    rw [show (3:ℕ) = Fintype.card ↥a by simp [ha]]
    rw [show r x = (q ⟨x,h⟩).val by simp [r,h]]
    exact (q _).isLt
  have inj : ∀ x ∈ vertices ({a}:Complex V), ∀ y ∈ vertices ({a}:Complex V),
      r x = r y → x = y := by
    intro x hx y hy h
    rw [vert] at hx hy
    simp [r,hx,hy] at h
    exact congrArg Subtype.val (q.injective (Fin.ext h))
  refine ⟨r,by rw [vert,ha],fun i hi => by rw [vert,ha]; exact bound _ hi,inj,?_,?_⟩
  · intro x hx y hy ne
    have := bound x hx
    have := bound y hy
    have hn : r x ≠ r y := fun h => ne (inj _ hx _ hy h)
    rw [vert,ha]
    rw [vert] at hx hy
    exact iff_of_true ⟨a,Finset.mem_singleton_self _,hx,hy,
      fun _ h _ _ => Finset.mem_singleton.mp h⟩ (by unfold Near; omega)
  · intro i j k l _ e _ _ _
    have := bound l (edge_vertices e).2
    omega

namespace Circular
variable (c : Circular D) {i j v : V}

def grow (v : V) (k : ℕ) (x : V) := if x = v then k else shift k (c.r x)

theorem grow_val {x : V} (hv : v ∉ vertices D) (hx : x ∈ vertices D) (k : ℕ) :
    c.grow v k x = shift k (c.r x) := by simp [grow,old_ne hv hx]

theorem grow_bound (hv : v ∉ vertices D) {k : ℕ} (hk : k ≤ (vertices D).card)
    {x : V} (hx : x ∈ insert v (vertices D)) : c.grow v k x < (vertices D).card + 1 := by
  rcases Finset.mem_insert.mp hx with h|h
  · subst x; simp [grow]; omega
  · rw [c.grow_val hv h]
    exact shift_bound _ (c.bound _ h)

theorem grow_inj (hv : v ∉ vertices D) {k : ℕ} {x y : V}
    (hx : x ∈ insert v (vertices D)) (hy : y ∈ insert v (vertices D))
    (he : c.grow v k x = c.grow v k y) : x = y := by
  rcases Finset.mem_insert.mp hx with a|a <;> rcases Finset.mem_insert.mp hy with b|b
  · exact a.trans b.symm
  · rw [a, c.grow_val hv b, show c.grow v k v = k by simp [grow]] at he
    exact (shift_ne k _ he.symm).elim
  · rw [b, c.grow_val hv a, show c.grow v k v = k by simp [grow]] at he
    exact (shift_ne k _ he).elim
  · rw [c.grow_val hv a,c.grow_val hv b] at he
    exact c.inj _ a _ b (shift_inj k he)

theorem grow_near (s : Side D i j) (hv : v ∉ vertices D) {k : ℕ}
    (hslot : Slot (vertices D).card (c.r i) (c.r j) k)
    {x y : V} (hx : x ∈ insert v (vertices D)) (hy : y ∈ insert v (vertices D))
    (ne : x ≠ y) : Side (glued D i j v) x y ↔
      Near ((vertices D).card+1) (c.grow v k x) (c.grow v k y) := by
  obtain ⟨hi,hj⟩ := side_vertices s
  have first' (a : V) (ha : a ∈ vertices D) : Side (glued D i j v) v a ↔
      Near ((vertices D).card+1) (c.grow v k v) (c.grow v k a) := by
    rw [new_side hv (old_ne hv ha), c.grow_val hv ha, show c.grow v k v = k by simp [grow],
      hslot.2.1 _ (c.bound _ ha)]
    exact or_congr ⟨congrArg c.r,c.inj _ ha _ hi⟩ ⟨congrArg c.r,c.inj _ ha _ hj⟩
  rcases Finset.mem_insert.mp hx with a|a <;> rcases Finset.mem_insert.mp hy with b|b
  · exact (ne (a.trans b.symm)).elim
  · rw [a]; exact first' _ b
  · rw [b, show Side (glued D i j v) x v ↔ Side (glued D i j v) v x from
      ⟨side_swap,side_swap⟩, near_sym]
    exact first' _ a
  · rw [old_side s hv a b ne, c.contact _ a _ b ne, c.grow_val hv a, c.grow_val hv b,
      hslot.2.2 _ (c.bound _ a) _ (c.bound _ b)]
    have eq (p : V) (hp : p ∈ vertices D) (q : V) (hq : q ∈ vertices D) :
        c.r p = c.r q ↔ p=q := ⟨c.inj _ hp _ hq, congrArg c.r⟩
    simp only [Pair, eq x a i hi, eq x a j hj, eq y b i hi, eq y b j hj]

theorem old_of_skip (s : Side D i j) (hv : v ∉ vertices D) {k : ℕ}
    (hslot : Slot (vertices D).card (c.r i) (c.r j) k)
    {x y : V} (h : Edge (glued D i j v) x y) (ne : x ≠ y)
    (skip : ¬Near ((vertices D).card+1) (c.grow v k x) (c.grow v k y)) :
    Edge D x y := by
  obtain ⟨hx,hy⟩ := edge_vertices h
  rw [membership s] at hx hy
  have no : ¬Side (glued D i j v) x y := fun p => skip ((c.grow_near s hv hslot hx hy ne).mp p)
  rcases Finset.mem_insert.mp hx with a|a
  · subst x
    exact (no ((new_side hv ne.symm).mpr (new_end hv h ne.symm))).elim
  rcases Finset.mem_insert.mp hy with b|b
  · subst y
    exact (no (side_swap ((new_side hv ne).mpr (new_end hv (edge_swap h) ne)))).elim
  exact edge_old s hv a b h

include c in
theorem extend (s : Side D i j) (ij : i ≠ j) (hv : v ∉ vertices D) :
    Nonempty (Circular (glued D i j v)) := by
  obtain ⟨hi,hj⟩ := side_vertices s
  obtain ⟨k,slot⟩ := choose_slot c.many (c.bound _ hi) (c.bound _ hj)
    ((c.contact _ hi _ hj ij).mp s)
  have sz : (vertices (glued D i j v)).card = (vertices D).card + 1 := by
    rw [membership s,Finset.card_insert_of_notMem hv]
  refine ⟨c.grow v k, by rw [sz]; have := c.many; omega, ?_, ?_, ?_, ?_⟩
  · rw [sz,membership s]
    exact fun _ h => c.grow_bound hv slot.1 h
  · rw [membership s]
    exact fun _ a _ b => c.grow_inj hv a b
  · rw [sz,membership s]
    exact fun _ a _ b => c.grow_near s hv slot a b
  · intro x y z w xz yw a b d
    have bw := (edge_vertices yw).2
    rw [membership s] at bw
    obtain ⟨p,q⟩ := never_near a b d (c.grow_bound hv slot.1 bw)
    have e := c.old_of_skip s hv slot xz (fun h => (a.trans b).ne (congrArg _ h)) p
    have f := c.old_of_skip s hv slot yw (fun h => (b.trans d).ne (congrArg _ h)) q
    obtain ⟨hx,hz⟩ := edge_vertices e
    obtain ⟨hy,hw⟩ := edge_vertices f
    rw [c.grow_val hv hx,c.grow_val hv hy] at a
    rw [c.grow_val hv hy,c.grow_val hv hz] at b
    rw [c.grow_val hv hz,c.grow_val hv hw] at d
    exact c.planar _ _ _ _ e f (shift_lt a) (shift_lt b) (shift_lt d)

end Circular

theorem order_exists (d : Polygon D) : Nonempty (Circular D) := by
  induction d with
  | start h => exact ⟨first h⟩
  | @ear D a e v _ ha he sub side fresh ih =>
    obtain ⟨i,j,ij,rfl⟩ := Finset.card_eq_two.mp he
    obtain ⟨c⟩ := ih
    have f : Side D i j :=
      ⟨a,ha,sub (by simp),sub (by simp),
        fun g hg u w => side g hg (Finset.insert_subset u (Finset.singleton_subset_iff.mpr w))⟩
    exact c.extend f ij fresh

end Oct.Motion.Number
