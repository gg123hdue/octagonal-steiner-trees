import MarkedSolid

/-!
Two connected subcomplexes may meet along an entire zero edge. Their
common simplex then need not be one abstract point. The projections below
are selected before passing to the zero-distance quotient. On a seam we
keep the exact representative on the left and send the right copy to the
chosen joint z.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] {L R D : Complex V} {p : V → Plane} {z : V}

structure Seam (L R : Complex V) (p : V → Plane) (z : V) : Prop where
  left : z ∈ vertices L
  right : z ∈ vertices R
  panelL : ∃ a ∈ L, vertices L ∩ vertices R ⊆ a
  panelR : ∃ a ∈ R, vertices L ∩ vertices R ⊆ a
  collapsed : ∀ i ∈ vertices L ∩ vertices R, p i = p z

theorem Joined.inclusion (sub : L ⊆ D) {x y : Point L}
    (r : Joined (panel L) (develop L p) x y) :
    Joined (panel D) (develop D p) (includePoint sub x) (includePoint sub y) := by
  obtain ⟨_,_,k⟩ := r
  obtain ⟨_,w⟩ := Route.inclusion (f:=id) k sub
  exact w.joined

namespace Seam

theorem symm (h : Seam L R p z) : Seam R L p z := by
  refine ⟨h.right,h.left,?_,?_,?_⟩ <;> rw [inter_comm]
  · exact h.panelR
  · exact h.panelL
  · exact h.collapsed

def lz (h : Seam L R p z) : Label L := ⟨z,h.left⟩
def rz (h : Seam L R p z) : Label R := ⟨z,h.right⟩
def joint (h : Seam L R p z) : Label (L ∪ R) := includeLabel subset_union_left h.lz

theorem solid (h : Seam L R p z) (g : Solid L p) (k : Solid R p) : Solid (L ∪ R) p := by
  have reach (x : Point (L ∪ R)) :
      Joined (panel (L ∪ R)) (develop (L ∪ R) p) x (asPoint _ h.joint) := by
    rcases realize_union.mp x.property with a|b
    · exact (g ⟨x.val,a⟩ (asPoint L h.lz)).inclusion subset_union_left
    · exact (k ⟨x.val,b⟩ (asPoint R h.rz)).inclusion subset_union_right
  exact fun x y => (reach x).trans (reach y).symm

def leftPoint (h : Seam L R p z) (x : Point (L ∪ R)) : Point L :=
  if hx : x.val ∈ realization L then ⟨x.val,hx⟩ else asPoint L h.lz

def rightPoint (h : Seam L R p z) (x : Point (L ∪ R)) : Point R :=
  if hx : x.val ∈ realization L then asPoint R h.rz else
    ⟨x.val,(realize_union.mp x.property).resolve_left hx⟩

def leftLabel (h : Seam L R p z) (i : Label (L ∪ R)) : Label L :=
  if hi : i.val ∈ vertices L then ⟨i.val,hi⟩ else h.lz

theorem right_if {i : Label (L ∪ R)} (hi : i.val ∉ vertices L) : i.val ∈ vertices R := by
  have mem : i.val ∈ vertices L ∪ vertices R := (congrArg (fun T : Finset V => i.val ∈ T) (union_vertices L R)).mp i.property
  exact (mem_union.mp mem).resolve_left hi

def rightLabel (h : Seam L R p z) (i : Label (L ∪ R)) : Label R :=
  if hi : i.val ∈ vertices L then h.rz else ⟨i.val,right_if hi⟩

theorem fixes (h : Seam L R p z) (i : Label (L ∪ R)) :
    h.leftPoint (asPoint _ i) = asPoint L (h.leftLabel i) ∧
    h.rightPoint (asPoint _ i) = asPoint R (h.rightLabel i) := by
  have mem : (asPoint (L ∪ R) i).val ∈ realization L ↔ i.val ∈ vertices L := dirac_hits _
  by_cases hi : i.val ∈ vertices L
  · simp only [leftPoint,rightPoint,leftLabel,rightLabel,dite_eq_left hi,dite_eq_left (mem.mpr hi)]
    exact ⟨rfl,trivial⟩
  · simp only [leftPoint,rightPoint,leftLabel,rightLabel,dite_eq_right hi,dite_eq_right (mem.not.mpr hi)]
    exact ⟨trivial,rfl⟩

theorem joint_zero (h : Seam L R p z) (g : Solid L p)
    (x : Point L) (rx : x.val ∈ realization R) :
    pathDist L p x (asPoint L h.lz) = 0 := by
  let J := vertices L ∩ vertices R
  have coeff : x.val ∈ simplex J := by
    let u : Point R := ⟨x.val,rx⟩
    apply shrink_simplex inter_subset_left (simplex_point x)
    intro i hi
    by_cases il : i ∈ vertices L
    · exact (simplex_point u).2.1 i (fun ir => hi (mem_inter.mpr ⟨il,ir⟩))
    · exact (simplex_point x).2.1 i il
  obtain ⟨a,ha,sub⟩ := h.panelL
  have hz : z ∈ J := mem_inter.mpr ⟨h.left,h.right⟩
  have hx : develop L p x = p z := by
    rw [develop,← evaluate_subset p (show J ⊆ vertices L from inter_subset_left) coeff]
    apply Plane.ext
    change ∑ i ∈ J, x.val i • (p i).pt = _
    calc
      _ = ∑ i ∈ J, x.val i • (p z).pt := sum_congr rfl fun i hi => by rw [h.collapsed i hi]
      _ = _ := by rw [← Finset.sum_smul,coeff.2.2,one_smul]
  rw [g.direct ha (simplex_subset sub coeff) (dirac_mem (sub hz)),hx,develop_vertex]
  exact dist_self _

theorem right_approx (h : Seam L R p z) (g : Solid L p) (k : Solid R p)
    (x : Point (L ∪ R)) (hx : x.val ∈ realization R) :
    pathDist L p (h.leftPoint x) (asPoint L h.lz) = 0 ∧
    pathDist R p (h.rightPoint x) ⟨x.val,hx⟩ = 0 := by
  by_cases inL : x.val ∈ realization L
  · rw [leftPoint,rightPoint,dite_eq_left inL,dite_eq_left inL,k.travel.sym]
    exact ⟨h.joint_zero g _ hx,h.symm.joint_zero k _ inL⟩
  · rw [leftPoint,rightPoint,dite_eq_right inL,dite_eq_right inL]
    exact ⟨g.travel.refl _,k.travel.refl _⟩

theorem step (h : Seam L R p z) (g : Solid L p) (k : Solid R p)
    (a : Finset V) (ha : a ∈ L ∪ R) (x y : Point (L ∪ R))
    (hx : x.val ∈ simplex a) (hy : y.val ∈ simplex a) :
    pathDist L p (h.leftPoint x) (h.leftPoint y) +
    pathDist R p (h.rightPoint x) (h.rightPoint y) ≤
      dist (develop (L ∪ R) p x) (develop (L ∪ R) p y) := by
  rcases mem_union.mp ha with l|r
  · have xl : x.val ∈ realization L := ⟨a,l,hx⟩
    have yl : y.val ∈ realization L := ⟨a,l,hy⟩
    simp only [leftPoint,rightPoint,dite_eq_left xl,dite_eq_left yl,k.travel.refl,add_zero]
    rw [g.direct l hx hy,same_development (x:=(⟨x.val,xl⟩ : Point L)) (y:=x) p rfl,
      same_development (x:=(⟨y.val,yl⟩ : Point L)) (y:=y) p rfl]
  · let u : Point R := ⟨x.val,a,r,hx⟩
    let v : Point R := ⟨y.val,a,r,hy⟩
    have ex : develop R p u = develop (L ∪ R) p x := same_development p rfl
    have ey : develop R p v = develop (L ∪ R) p y := same_development p rfl
    have base : pathDist R p u v =
        dist (develop (L ∪ R) p x) (develop (L ∪ R) p y) := by rw [k.direct r hx hy,ex,ey]
    obtain ⟨xl,xr⟩ := h.right_approx g k x u.property
    obtain ⟨yl,yr⟩ := h.right_approx g k y v.property
    have lcost := g.travel.tri (h.leftPoint x) (asPoint L h.lz) (h.leftPoint y)
    rw [g.travel.sym (asPoint L h.lz) (h.leftPoint y),xl,yl] at lcost
    have rcost := k.travel.tri (h.rightPoint x) u (h.rightPoint y)
    have extra := k.travel.tri u v (h.rightPoint y)
    change pathDist R p (h.rightPoint x) u = 0 at xr
    change pathDist R p (h.rightPoint y) v = 0 at yr
    rw [k.travel.sym v (h.rightPoint y),yr,base] at extra
    rw [xr] at rcost
    linarith

theorem steiner (h : Seam L R p z) (g : Solid L p) (k : Solid R p)
    (A : Finset (Label (L ∪ R))) :
    markedS L p (A.image h.leftLabel) + markedS R p (A.image h.rightLabel) ≤
      markedS (L ∪ R) p A :=
  (h.solid g k).both g k h.leftPoint h.rightPoint h.leftLabel h.rightLabel
    (fun i => (h.fixes i).1) (fun i => (h.fixes i).2) (h.step g k) A

end Seam
end Oct.Marked
