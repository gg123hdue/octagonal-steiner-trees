import OctOneSidedProbe
import OctOneSidedCount
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Proximity
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w h : V} {m : ℝ}

open Oct.Model Oct.LocalBound

/-- A large star on only the first side. -/
def Resolved (P : List Block) (D : ℝ) := ∀ a ∈ P, 1024*D ≤ a.scale

theorem resolve_gap (p : Layout s A P) (large : Resolved P D)
    (hx : x ∈ actualHubs P) (hz : z ∈ actualHubs P) (ne : x ≠ z) :
    256*D ≤ dist x z := by
  obtain ⟨a,ma,v⟩ := actualHubs_iff.mp hx
  obtain ⟨_,_,_,_,f⟩ := v.frame
  linarith only [node_bound p ma f (actualHubs_iff.mp hz).vertex ne,large _ ma]

theorem cover_hubs (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (large : Resolved P D) :
    ∃ F : Plane → Plane, (actualHubs P).image F ⊆ actualHubs Q ∧
      Set.InjOn F (↑(actualHubs P)) ∧ ∀ x ∈ actualHubs P, dist x (F x) ≤ 80*D := by
  have each (x : Plane) : ∃ y, x ∈ actualHubs P → y ∈ actualHubs Q ∧ dist x y ≤ 80*D := by
    by_cases present : x ∈ actualHubs P
    · obtain ⟨a,ma,w⟩ := actualHubs_iff.mp present
      obtain ⟨_,_,_,_,fr⟩ := w.frame
      obtain ⟨y,h,g⟩ := lone_hub p q ma fr (large _ ma) pq qp hd
      exact ⟨_,fun _ => ⟨actualHubs_iff.mpr h,g⟩⟩
    exact ⟨x,fun h => (present h).elim⟩
  choose F ok using each
  refine ⟨F,?_,?_,fun x m => (ok _ m).2⟩
  · intro y my
    obtain ⟨x,h,rfl⟩ := mem_image.mp my
    exact (ok _ h).1
  intro x hx y hy eq
  by_contra ne
  have pr := (ok _ hx).2
  rw [eq] at pr
  linarith only [pr,(ok _ hy).2,dist_triangle x (F y) y,dist_comm y (F y),hd,
    resolve_gap p large hx hy ne]

theorem cannot_drop (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (large : Resolved P D) : P.length ≤ Q.length := by
  obtain ⟨F,sub,inj,_⟩ := cover_hubs p q hd pq qp large
  have le := card_le_card sub
  rw [card_image_of_injOn inj,hub_count p,hub_count q] at le
  omega

theorem second_room (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (large : Resolved P D)
    (budget : Q.length ≤ P.length) : Room Q D := by
  obtain ⟨F,sub,inj,cost⟩ := cover_hubs p q hd pq qp large
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injOn inj,hub_count p,hub_count q];omega)
  intro b mb
  have low : b.place J₁ ∈ (actualHubs P).image F := by
    rw [eq];exact actualHubs_iff.mpr ⟨b,mb,.inr (.inl rfl)⟩
  have high : b.place J₂ ∈ (actualHubs P).image F := by
    rw [eq];exact actualHubs_iff.mpr ⟨b,mb,.inr (.inr (.inl rfl))⟩
  obtain ⟨x,mx,dx⟩ := mem_image.mp low
  obtain ⟨y,my,dy⟩ := mem_image.mp high
  have dist0 : dist (F x) (F y) = b.scale * (1/2) := by rw [dx,dy,b.lengths,arm7]
  have ne : x ≠ y := by
    intro same
    rw [same,dist_self] at dist0
    linarith [b.pos]
  linarith only [hd,dist0,cost x mx,cost y my,dist_triangle x (F x) y,dist_triangle (F x) (F y) y,
    dist_comm (F y) y,resolve_gap p large mx my ne]

theorem one_sided (p : Layout s A P) (q : Layout t B Q)
    (large : Resolved P (Metric.hausdorffDist (ink P) (ink Q)))
    (budget : Q.length ≤ P.length) :
    Room P (Metric.hausdorffDist (ink P) (ink Q)) ∧ Room Q (Metric.hausdorffDist (ink P) (ink Q)) := by
  have dn : 0 ≤ Metric.hausdorffDist (ink P) (ink Q) := Metric.hausdorffDist_nonneg
  refine ⟨fun a ma => by linarith only [large _ ma,dn],?_⟩
  rcases dn.eq_or_lt with e|hd
  · intro b _
    rw [← e,mul_zero];exact b.pos.le
  have qp := direct_near q p
  rw [Metric.hausdorffDist_comm] at qp
  exact second_room p q hd (direct_near p q) qp large budget

end Oct.Proximity
#print axioms Oct.Proximity.cannot_drop
#print axioms Oct.Proximity.one_sided
