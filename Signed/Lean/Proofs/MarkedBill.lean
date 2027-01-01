import MarkedReserve
import OctSmoothCost

/-! The cost of a normalized signed tree on a possibly degenerate
auxiliary complex. A strict gap on fewer terminals forces the images
of all terminal indices to be distinct whenever the price is positive
and equality holds. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open scoped Classical
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Smooth Oct.Lattice
variable {V M J : Type} [DecidableEq V] {A : Tree M J}
  {D B : Complex V} {p : V → XY} {a : Option M → Label D}
  {t : ℝ} {l : M ⊕ J → ℝ} {f : Tree.Node M J → Point D}

theorem Carried.oct (h : Carried A D a p t l f) (g : Solid D (dev p)) (e : M ⊕ J) :
    pathDist D (dev p) (f (A.parent e)) (f (some e)) = N (A.diff t l e) := by
  let π := fun x => (develop D (dev p) x).pt
  have tight : gauge D p (f (A.parent e)) (f (some e)) =
      G 0 (π (f (A.parent e)) - π (f (some e))) := by
    rw [h.gauge_eq g,Rounded.G_sub_comm,←h.diff]
  rw [← h.diff,N_sub_comm]
  refine le_antisymm ?_ (g _ _).chord
  obtain ⟨_,_,r⟩ := ((g (f (A.parent e)) (f (some e))).changeDev
    (smDev D p 0)).attained closed_panel (smDev_cont _ _ _)
  exact (transfer_route (π:=π) Plane.mk N (fun _ _ => rfl)
    (by simp [N]) N_smul r tight).bound

theorem Carried.distance (h : Carried A D a p t l f) (g : Solid D (dev p))
    (lo : 0 ≤ t) (hi : t ≤ 1) (nn : ∀ e, 0 ≤ l e) (e : M ⊕ J) :
    pathDist D (dev p) (f (A.parent e)) (f (some e)) = l e := by
  rw [h.oct g]
  change N ((A.sgn e * l e) • Motion.ray t (A.colour e)) = _
  have ab : |A.sgn e|=1 := by
    nlinarith [A.unit e,sq_abs (A.sgn e),abs_nonneg (A.sgn e)]
  rw [N_smul,Motion.ray_unit lo hi,abs_mul,abs_of_nonneg (nn _),ab,mul_one,one_mul]

variable [Fintype M]
def stamp (a : Option M → Label D) := univ.image a

theorem Reserve.injective (g : Reserve D p (Fintype.card (Option M)))
    (pos : 0 < alpha * plain D (stamp a) p)
    (ge : cost D (stamp a) p ≤ alpha * plain D (stamp a) p) : Function.Injective a := by
  have eq : (univ.image a).card = (univ : Finset (Option M)).card :=
    le_antisymm card_image_le ((card_univ).trans_le (g.gap _ pos ge))
  exact fun _ _ h => card_image_iff.mp eq (mem_univ _) (mem_univ _) h

variable [Fintype J]

structure Earned (A : Tree M J) (D : Complex V) (a : Option M → Label D) (p : V → XY)
    (t : ℝ) (l : M ⊕ J → ℝ) : Prop where
  witness : ∃ f, Carried A D a p t l f
  lo : 0 ≤ t
  hi : t ≤ 1
  nonneg : ∀ e, 0 ≤ l e
  one : ∑ e, l e = 1
  value : 1 ≤ alpha * plain D (stamp a) p

theorem charge (g : Solid D (dev p)) (A : Tree M J)
    (marks : ∀ i, f (leaf i) = asPoint D (a i)) :
    cost D (stamp a) p ≤ ∑ e, pathDist D (dev p) (f (A.parent e)) (f (some e)) := by
  refine A.cost_le f g.travel _ ?_ _ (fun _ => le_rfl)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hi
  exact ⟨_,marks b⟩

theorem Earned.cost_le (h : Earned A D a p t l) (g : Solid D (dev p)) :
    cost D (stamp a) p ≤ 1 := by
  obtain ⟨f,u⟩ := h.witness
  refine (charge g A u.mark).trans_eq ?_
  rw [←h.one]
  exact sum_congr rfl fun e _ => u.distance g h.lo h.hi h.nonneg e

theorem Earned.injective (h : Earned A D a p t l) (g : Reserve D p (Fintype.card (Option M))) :
    Function.Injective a :=
  g.injective (zero_lt_one.trans_le h.value) ((h.cost_le g.solid).trans h.value)

end Oct.Marked
