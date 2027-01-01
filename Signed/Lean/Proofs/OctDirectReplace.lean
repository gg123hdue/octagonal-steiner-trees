import OctDirectIncidence
import OctDirectStar

/-! Prove that local moves produce real networks with the same terminals. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Marked Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K L : Net}

variable {O E a b : Plane}

def around (O E a p q : Plane) (B : Plane → Prop) (K : Net) :=
  (p,O)::(q,E)::linkMap (ports O E a p q B) K

def beyond (O E a p q : Plane) (K : Net) :=
  (p,O)::linkMap (ports O E a p q (fun _ => True)) K

theorem around_network (h : Network s K) (O E a p q : Plane) (B : Plane → Prop) :
    Network s (around O E a p q B K) := by
  apply map_network (base:=id) (L:=[(p,O),(q,E)]) h (fun _ _ => rfl)
  intro i j
  change Marked.Linked _ i (ports O E a p q B i j)
  unfold ports
  split
  · rename_i c
    rw [c.1]
    exact (linked_edge List.mem_cons_self).symm
  split
  · rename_i c
    rw [c.1]
    exact (linked_edge (List.mem_cons_of_mem _ List.mem_cons_self)).symm
  exact Marked.Linked.self _ _

theorem beyond_network (h : Network s K) (ne : E ≠ O) (f : E ∉ s) (a p q : Plane) :
    Network s (beyond O E a p q K) := by
  apply map_network (base:=fun i => if i=E then q else i) (L:=[(p,O)]) h
    (fun i hi => ite_eq_right (show i ≠ E from fun eq => f (eq ▸ hi)))
  intro i j
  by_cases c : i=E
  · simp only [ports,c,ne,false_and,ite_false,or_true,and_true,ite_true]
    exact Marked.Linked.self _ _
  rw [ite_eq_right c]
  unfold ports
  split
  · rename_i e
    rw [e.1]
    exact (linked_edge List.mem_cons_self).symm
  simp only [c,false_and,ite_false]
  exact Marked.Linked.self _ _

def addAt (x : Plane) (P : V) := Plane.mk (x.pt+P)

theorem Live.around_cost (h : Live s K) (d : Plane → Plane → ℝ) (H : V → ℝ)
    (sym : ∀ x y, d x y = d y x)
    (form : ∀ x y, d x y = H (x.pt-y.pt))
    (oe : E ∈ neighbours K O) (aa : a ∈ (neighbours K O).erase E)
    (bb : b ∈ (neighbours K E).erase O) (P Q : V) :
    weight d (around O E a (addAt O P) (addAt E Q) (· = b) K) =
      weight d K + CrossDelta H O E a b P Q := by
  rw [around,weight_cons,weight_cons,h.bill d sym oe aa,Finset.sum_ite_eq',
    ite_eq_left bb,CrossDelta]
  simp only [form,addAt,add_sub_cancel_left,sub_add_eq_sub_sub,
    add_sub_right_comm E.pt Q O.pt]
  ring

theorem Live.beyond_cost (h : Live s K) (d : Plane → Plane → ℝ) (H : V → ℝ)
    (sym : ∀ x y, d x y = d y x)
    (form : ∀ x y, d x y = H (x.pt-y.pt))
    (oe : E ∈ neighbours K O) (aa : a ∈ (neighbours K O).erase E)
    (P Q : V) :
    weight d (beyond O E a (addAt O P) (addAt E Q) K) =
      weight d K + TripodDelta H O E a (neighbours K E) P Q := by
  rw [beyond,weight_cons,h.bill d sym oe aa,TripodDelta]
  simp only [ite_true,form,addAt,add_sub_cancel_left,sub_add_eq_sub_sub,
    add_sub_right_comm E.pt Q O.pt]
  ring

theorem Live.star (h : Live s K) (O : Plane) : StarOK O (neighbours K O) := by
  refine ⟨h.noLoop O,?_⟩
  intro a ha E oe ne P
  let p := addAt O P
  have aa : a ∈ (neighbours K O).erase E := mem_erase.mpr ⟨ne,ha⟩
  have work := h.primary.trans_le (steiner_le Oct.Motion.PlaneLift.travel
    (around_network h.spans O E a p E (fun _ => False)))
  rw [around,weight_cons,weight_cons,h.bill dist dist_comm oe aa,
    dist_self] at work
  have eq : dist p O = N P := by simp [p,addAt,Plane.dist_def]
  rw [eq] at work
  simp only [p,Plane.dist_def,addAt,sub_add_eq_sub_sub,ite_false,Finset.sum_const_zero]
    at work
  linarith only [work]

theorem Live.degree_max (h : Live s K) (O : Plane) : (neighbours K O).card ≤ 4 :=
  degree_le_four (fun _ hi _ hj ne => (h.star O).compatible hi hj ne)

end Oct.Direct

#print axioms Oct.Direct.Live.star
