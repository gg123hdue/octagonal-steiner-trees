import OctLatticeIncidence

/-!
Retraction of every admissible incidence route across a one-terminal cut.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

def foldTo (l : Finset Plane) (v z : Plane) : Plane :=
  if z ∈ l then z else v

variable {s l r : Finset Plane} {v x y : Plane} {P Q : List Block} {a : ℝ}

theorem foldTo_self (v : Plane) (hz : x ∈ l) : foldTo l v x = x :=
  ite_eq_left hz

theorem Divide.fold (d : Divide s l r v) (hz : x ∈ r) : foldTo l v x = v := by
  unfold foldTo
  split
  · rename_i hp
    have t : x ∈ l ∩ r := mem_inter.mpr ⟨hp,hz⟩
    rwa [d.joint,mem_singleton] at t
  rfl

theorem Divide.retract (d : Divide s l r v) (g : Covers l P) (h : Covers r Q)
    (z : Route (P++Q) a x y) : Route P a (foldTo l v x) (foldTo l v y) := by
  induction z with
  | refl => exact .refl _
  | hop m k hx hy =>
    rcases List.mem_append.mp m with f|f
    · rw [foldTo_self v (g.member f hx),foldTo_self v (g.member f hy)]
      exact .hop f k hx hy
    rw [d.fold (h.member f hx),d.fold (h.member f hy)]
    exact .refl _
  | trans _ _ i j => exact i.trans j

theorem Routes.exchange (h : Routes s P) (perm : P.Perm Q) : Routes s Q :=
  fun x hx y hy => (h x hx y hy).mono (fun _ hb => perm.mem_iff.mp hb) le_rfl

theorem Divide.routes (d : Divide s l r v) (g : Covers l P) (h : Covers r Q)
    (z : Routes s (P++Q)) : Routes l P := by
  intro x hx y hy
  have p := d.retract g h (z _ (d.lc hx) _ (d.lc hy))
  rwa [foldTo_self v hx,foldTo_self v hy] at p

theorem Divide.bridge (d : Divide s l r v) (g : Covers l P) (h : Covers r Q)
    (z : Routes s (P++Q)) : Compatible l r v := by
  intro x hx y hy
  have u := d.retract g h (z _ (d.lc hx) _ (d.rc hy))
  rw [foldTo_self v hx,d.fold hy] at u
  have w := d.flip.retract h g (z.exchange List.perm_append_comm _ (d.lc hx) _ (d.rc hy))
  rw [d.flip.fold hx,foldTo_self v hy] at w
  exact max_le (u.lower g dist_nonneg) (w.lower h dist_nonneg)

theorem Branches.accept (t : Branches s P) (h : Routes s P) : ∃ A, Layout s A P := by
  induction t with
  | one b => exact ⟨_,.one b⟩
  | glue d a b i j =>
    obtain ⟨A,g⟩ := i (d.routes a.cover b.cover h)
    obtain ⟨B,k⟩ := j (d.flip.routes b.cover a.cover (h.exchange List.perm_append_comm))
    refine ⟨_,.join d g k ?_⟩
    intro x hx y hy
    rw [← g.tracks _ hx _ d.both.1,← k.tracks _ d.both.2 _ hy]
    exact d.bridge a.cover b.cover h x hx y hy

end Assembly

end
end Oct.Lattice
