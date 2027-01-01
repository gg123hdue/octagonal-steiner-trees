import MarkedLift
import MarkedSeparate

/-! Remember the lifts of the prescribed junctions and the straight
subdivision of every edge while growing the unfolded polygon. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Unfold
open Oct.Marked Oct.Motion Oct.Lattice Oct.Smooth Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {T : Complex V} {p : V → Plane}
    {D B : Complex (Copy V)} {x y z : Plane} {a b c : Finset (Copy V)}

structure At (T : Complex V) (p : V → Plane) (D : Complex (Copy V))
    (x : Plane) (a : Finset (Copy V)) : Prop where
  region : x ∈ Marked.region T p
  below : source a = carrier T p x
  panel : ∃ A ∈ D, a ⊆ A

theorem At.mono (h : At T p D x a) (sub : D ⊆ B) : At T p B x a := by
  obtain ⟨A,ha,ad⟩ := h.panel
  exact ⟨h.region,h.below,A,sub ha,ad⟩

theorem At.rep (h : At T p D x a) (g : TriMesh T) (s : Sheet T D) :
    Represents (pull p) a x := by
  obtain ⟨A,ha,ad⟩ := h.panel
  refine Represents.transfer ?_ ((s.inj g ha).mono ad)
  rw [h.below]
  exact carrier_rep h.region

theorem At.vertex {v : V} (h : At T p D (p v) a)
    (g : TriMesh T) (s : Sheet T D) (emb : Embedded T p) (hv : v ∈ vertices T) :
    ∃ i : Label D, i.val.1 = v ∧ a = {i.val} := by
  obtain ⟨A,ha,ad⟩ := h.panel
  have eq := h.below.trans (emb.at_vertex hv)
  have ct := s.card_subset g ha ad
  rw [eq,card_singleton] at ct
  obtain ⟨i,rfl⟩ := card_eq_one.mp ct.symm
  exact ⟨⟨i,mem_vertices.mpr ⟨A,ha,ad (by simp)⟩⟩,by simpa [source] using eq,rfl⟩

def total (x y : Plane) := G 0 (x.pt-y.pt)

theorem total_symm (x y : Plane) : total x y = total y x := Rounded.G_sub_comm _ _ _

theorem piece (x y : Plane) (t u : ℝ) :
    total (line x y t) (line x y u) = |t-u| * total x y := by
  rw [total_symm x y]
  simp only [total,line,add_sub_add_left_eq_sub,←sub_smul,G_smul]

theorem total_add (x y : Plane) {t u : ℝ} (ht : 0 ≤ t) (tu : t < u) :
    total x (line x y t) + total (line x y t) (line x y u) = total x (line x y u) := by
  have h (s : ℝ) (hs : 0 ≤ s) : total x (line x y s) = s * total x y := by
    have h0 := piece x y 0 s
    rwa [line_zero,zero_sub,abs_neg,abs_of_nonneg hs] at h0
  rw [h _ ht,h _ (ht.trans tu.le),piece,abs_of_neg (sub_neg.mpr tu)]
  ring

inductive Run (T : Complex V) (p : V → Plane) (D : Complex (Copy V)) :
    Plane → Finset (Copy V) → Plane → Finset (Copy V) → Prop
  | tile {x y : Plane} {a b m : Finset (Copy V)}
      (hm : m ∈ D) (ha : a ⊆ m) (hb : b ⊆ m) : Run T p D x a y b
  | paste {x y z : Plane} {a b c : Finset (Copy V)}
      (l : Run T p D x a y b) (r : Run T p D y b z c) (mid : At T p D y b)
      (add : total x y + total y z = total x z) : Run T p D x a z c

theorem Run.mono (h : Run T p D x a y b) (sub : D ⊆ B) : Run T p B x a y b := by
  induction h with
  | tile hm ha hb => exact .tile (sub hm) ha hb
  | paste _ _ mid eq l r => exact .paste l r (mid.mono sub) eq

theorem Run.symm (h : Run T p D x a y b) : Run T p D y b x a := by
  induction h with
  | tile hm ha hb => exact .tile hm hb ha
  | @paste x y z a b c _ _ mid eq l r =>
    refine .paste r l mid ?_
    rw [total_symm z y,total_symm y x,total_symm z x,add_comm,eq]

end Oct.Unfold
