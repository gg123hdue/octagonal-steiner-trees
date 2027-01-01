import OctLatticeMinimum
import MarkedEdgeSplit

/-!
Choosing the root off the terminal set in an indecomposable planar minimum.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

variable {s : Finset Plane} {K L : List (Plane × Plane)} {x y : Plane}

def Uncut (s : Finset Plane) : Prop :=
  Extremal.Uncut dist (Subtype.val : ↥s → Plane) univ

theorem original_sites (s : Finset Plane) :
    univ.image (Subtype.val : ↥s → Plane) = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.property
  exact fun hx => mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩

theorem optimum (s : Finset Plane) : ∃ K, Optimal dist s K := by
  obtain ⟨U,sub,T,_⟩ := plane_attains s
  obtain ⟨K,connected,c⟩ := tree_network T
  exact optimal_of_minimum travel (fun x hx y hy => connected x (sub hx) y (sub hy)) c

/-- Contacts with a terminal occur only at the endpoint of a unique edge. -/
structure FreeTips (s : Finset Plane) (K : List (Plane × Plane)) : Prop where
  simple : K.Nodup
  distinct : ∀ e ∈ K, e.1 ≠ e.2
  ends : ∀ e ∈ K, ∀ z ∈ s, dist e.1 z + dist z e.2 = dist e.1 e.2 →
    inc z e ∧ ∀ f ∈ K, f ≠ e → ¬ inc z f

theorem free (uncut : Uncut s) (h : Optimal dist s K) : FreeTips s K := by
  refine ⟨h.nodup,fun _ he => h.distinct he,?_⟩
  rintro ⟨a,b⟩ he z hz eq
  have H := h.perm (List.perm_cons_erase he)
  rw [← original_sites s] at H
  have side := H.label_split (fun _ _ => dist_pos.mpr) uncut ⟨z,hz⟩ eq
  change (z=a ∧ _) ∨ (z=b ∧ _) at side
  have other (f : Plane × Plane) (hf : f ∈ K) (ne : f ≠ (a,b)) :
      f ∈ K.erase (a,b) :=
    (List.mem_cons.mp ((List.perm_cons_erase he).mem_iff.mp hf)).resolve_left ne
  rcases side with ⟨rfl,g⟩|⟨rfl,g⟩
  · exact ⟨.inl rfl,fun f hf ne => g f (other f hf ne)⟩
  · exact ⟨.inr rfl,fun f hf ne => g f (other f hf ne)⟩

namespace FreeTips

theorem sub (h : FreeTips s K) (g : L.Sublist K) : FreeTips s L := by
  refine ⟨h.simple.sublist g,fun e he => h.distinct e (g.subset he),?_⟩
  intro e he z hz eq
  obtain ⟨a,b⟩ := h.ends e (g.subset he) z hz eq
  exact ⟨a,fun f hf => b f (g.subset hf)⟩

theorem isolate (h : FreeTips s K) {e : Plane × Plane} (he : e ∈ K)
    (hx : x ∈ s) (hit : inc x e) : ∀ f ∈ K.erase e, ¬ inc x f := by
  have cost : dist e.1 x + dist x e.2 = dist e.1 e.2 := by
    rcases hit with rfl|rfl <;> simp
  intro f hf
  have ne : f ≠ e := by
    rintro rfl
    exact (List.nodup_cons.mp ((List.perm_cons_erase he).nodup_iff.mp h.simple)).1 hf
  exact (h.ends e he x hx cost).2 f (List.mem_of_mem_erase hf) ne

theorem clear (h : FreeTips s K) (edge : (x,y) ∈ K ∨ (y,x) ∈ K)
    (out : x ∉ s) (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) (z : ↥s) :
    line x y t ≠ z.val := by
  intro eq
  have cost := line_add x y ht.1 ht.2
  rw [line_one,eq] at cost
  have head : z.val ≠ x := fun e => out (e ▸ z.property)
  have done : x ≠ y ∧ z.val = y := by
    rcases edge with g|g
    · exact ⟨h.distinct _ g,(h.ends _ g _ z.property cost).1.resolve_left head⟩
    have swap : dist y z.val + dist z.val x = dist y x := by
      rw [dist_comm y _,dist_comm _ x,add_comm,cost,dist_comm]
    exact ⟨(h.distinct _ g).symm,(h.ends _ g _ z.property swap).1.resolve_right head⟩
  have e := line_dist x y t 1
  rw [line_one,eq,done.2,dist_self] at e
  exact (mul_pos (abs_pos.mpr (sub_ne_zero.mpr ht.2.ne)) (dist_pos.mpr done.1)).ne e

theorem no_terminal_pair (h : FreeTips s K) (net : Network s K) (many : 3 ≤ s.card)
    (he : (x,y) ∈ K) (hx : x ∈ s) (hy : y ∈ s) : False := by
  have sx := h.isolate he hx (.inl rfl)
  have sy := h.isolate he hy (.inr rfl)
  have sub : s ⊆ ({x,y} : Finset Plane) := by
    intro z hz
    have t := net x hx z hz (fun i => i ∈ ({x,y} : Finset Plane))
    apply (t ?_).mp (by simp)
    intro e hit
    rcases List.mem_cons.mp ((List.perm_cons_erase he).mem_iff.mp hit) with rfl|g
    · simp
    have a := sx e g
    have b := sy e g
    simp only [inc] at a b
    simp only [mem_insert,mem_singleton]
    grind
  have small := (card_le_card sub).trans (card_le_two (a:=x) (b:=y))
  omega

theorem root (h : FreeTips s K) (net : Network s K) (many : 3 ≤ s.card) :
    ∃ z ∉ s, Reaches {z} s K := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨⟨a,b⟩,he,atx⟩ := net.in_nodes (by omega) hx
  change x = a ∨ x = b at atx
  have go (z : Plane) (l : Linked K z x) : Reaches {z} s K := by
    intro P hp hk y hy
    exact (l.trans (net _ hx _ hy) P hk).mp (hp _ (mem_singleton_self _))
  rcases atx with rfl|rfl
  · exact ⟨b,h.no_terminal_pair net many he hx,go b (linked_edge he).symm⟩
  exact ⟨a,fun ha => h.no_terminal_pair net many he ha hx,go a (linked_edge he)⟩

end FreeTips

end Assembly

end
end Oct.Lattice
