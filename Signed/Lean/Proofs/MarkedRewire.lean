import MarkedLeaves

/-!
Two explicit competitors. Transfer two selected arms to a new junction
and pay one extra link back. Alternatively move the entire star when its
centre is not a required mark.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {X : Type} [DecidableEq X] {d : X → X → ℝ} {A : Finset X}
  {K L : List (X × X)} {m x y z : X}

namespace Optimal

theorem move_two (h : Optimal d A K) (a : x ∈ neighbours K m)
    (b : y ∈ neighbours K m) (xy : x≠y) (w : X) :
    d m x + d m y ≤ d w x + d w y + d m w := by
  obtain ⟨L,p⟩ := pull_out a
  rw [p.at_x] at b
  obtain ⟨R,r⟩ := pull_out ((mem_insert.mp b).resolve_left xy.symm)
  have g : Optimal d A ((m,y)::(m,x)::R) := by
    rcases r with e|e
    · exact (p.optimal h).perm ((e.cons _).trans (List.Perm.swap _ _ _))
    · exact ((p.optimal h).perm ((e.cons _).trans (List.Perm.swap _ _ _))).swap
  have n : Network A ((w,x)::(w,y)::(m,w)::R) := by
    intro u hu v hv P q
    apply g.network u hu v hv P
    intro f hf
    have a : P w ↔ P x := q (w,x) (by simp)
    have b : P w ↔ P y := q (w,y) (by simp)
    have c : P m ↔ P w := q (m,w) (by simp)
    rcases List.mem_cons.mp hf with rfl|hf
    · exact c.trans b
    · rcases List.mem_cons.mp hf with rfl|k
      · exact c.trans a
      · exact q f (by simp [k])
  have k := g.compare n
  simp only [weight_cons] at k
  linarith

theorem star_sum (h : Optimal d A K) (m : X) (f : X → ℝ) :
    ∑ y ∈ neighbours K m, f y = ((through m K).map (f ∘ other m)).sum := by
  have nd : (through m K).Nodup := h.nodup.filter _
  have e : ((through m K).toFinset.image (other m)).card = (through m K).toFinset.card :=
    (h.degree m).trans (List.toFinset_card_of_nodup nd).symm
  rw [neighbours,sum_image (card_image_iff.mp e)]
  exact List.sum_toFinset (f ∘ other m) nd

theorem move_star (h : Optimal d A K) (out : m ∉ A) (w : X) :
    ∑ y ∈ neighbours K m, d m y ≤ ∑ y ∈ neighbours K m, d w y := by
  let L := K.filter (fun e => !(decide (inc m e)))
  have pm : K.Perm (through m K ++ L) :=
    (List.filter_append_perm (fun e => decide (inc m e)) K).symm
  have rest : ∀ e ∈ L, ¬ inc m e := by
    intro e he
    simpa using (List.mem_filter.mp he).2
  let H := (through m K).map fun e => (w,other m e)
  have n : Network A (H ++ L) :=
    h.network.splice out w pm rest (fun _ he => linked_edge (List.mem_map_of_mem he))
  have c := h.compare n
  rw [weight_perm d pm,weight_append,weight_append,add_le_add_iff_right] at c
  have old : weight d (through m K) = ((through m K).map (d m ∘ other m)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    exact (h.travel.other_dist (of_decide_eq_true (List.mem_filter.mp he).2)).symm
  rw [h.star_sum,h.star_sum]
  rw [old] at c
  simpa only [H,weight,List.map_map,Function.comp_def] using c

theorem move_three (h : Optimal d A K) (out : m ∉ A) (eq : neighbours K m = {x,y,z})
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (w : X) :
    d m x + d m y + d m z ≤ d w x + d w y + d w z := by
  have k := h.move_star out w
  simp [eq,xy,xz,yz] at k
  linarith

end Optimal
end Oct.Marked
