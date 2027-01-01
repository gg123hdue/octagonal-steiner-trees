import MarkedOrient
import MarkedPositive

/-!
Positive signed triangles give locally injective developments. The
barycentric proof also shows why an edge between two triangles cannot
fold even if distant parts of the disk overlap.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane}
  {a b : Finset V} {i j k u v : V} {x y : Point D}

theorem vertex_turn (p : V → Plane) (n : a.card=3) (eq : a={i,j,k})
    {w : V → ℝ} (hw : w ∈ simplex a) :
    turn (p i) (p j) (evaluate p a w) = w k * turn (p i) (p j) (p k) := by
  obtain ⟨ij,ik,jk⟩ := three_distinct n eq
  have sum := hw.2.2
  simp [eq,ij,ik,jk] at sum
  have coeff : w i = 1-(w j+w k) := by linarith
  simp [turn,Lattice.det,evaluate,eq,ij,ik,jk,coeff]
  ring

theorem Polygon.face_turn (g : Polygon D) (p : V → Plane)
    (ha : a ∈ D) (eq : a={i,j,k}) (hx : x.val ∈ simplex a) :
    turn (p i) (p j) (develop D p x) = x.val k * turn (p i) (p j) (p k) := by
  rw [develop,← evaluate_subset p (in_vertices ha) hx]
  exact vertex_turn p (g.card _ ha) eq hx

theorem Polygon.face_inj (g : Polygon D) (ha : a ∈ D) (nf : ¬ Flat p a)
    (hx : x.val ∈ simplex a) (hy : y.val ∈ simplex a)
    (e : develop D p x=develop D p y) : x=y := by
  have coord {i j k : V} (eq : a={i,j,k}) : x.val k=y.val k := by
    have diff := ((flat_iff p (g.card _ ha) eq).not.mp nf)
    apply mul_right_cancel₀ diff
    rw [← g.face_turn (x:=x) p ha eq hx,← g.face_turn (x:=y) p ha eq hy,e]
  obtain ⟨i,j,k,_,_,_,eq⟩ := card_eq_three.mp (g.card _ ha)
  apply Subtype.ext
  funext t
  by_cases ht : t ∈ a
  · simp only [eq,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · apply coord (i:=j) (j:=k)
      rw [eq];ext;simp;grind
    · apply coord (i:=i) (j:=k)
      rw [eq];ext;simp;grind
    · exact coord eq
  · exact (hx.2.1 _ ht).trans (hy.2.1 _ ht).symm

theorem Polygon.transverse (g : Polygon D) (ha : a ∈ D) (hb : b ∈ D)
    (na : ¬ Flat p a) (nb : ¬ Flat p b) (ea : a={i,j,u}) (eb : b={i,j,v})
    (qa : 0 ≤ turn (p i) (p j) (p u)) (qb : 0 ≤ turn (p j) (p i) (p v))
    (hx : x.val ∈ simplex a) (hy : y.val ∈ simplex b)
    (e : develop D p x=develop D p y) : x=y := by
  have ta := g.face_turn (x:=x) p ha ea hx
  have tb := g.face_turn (x:=y) p hb eb hy
  rw [turn_rev] at qb
  rw [e,tb] at ta
  have qa' : 0 < turn (p i) (p j) (p u) :=
    lt_of_le_of_ne qa (Ne.symm ((flat_iff p (g.card _ ha) ea).not.mp na))
  have zero : x.val u = 0 := by
    by_contra ne
    have pos := mul_pos (lt_of_le_of_ne (hx.1 u) (Ne.symm ne)) qa'
    have neg := mul_nonpos_of_nonneg_of_nonpos (hy.1 v)
      (show turn (p i) (p j) (p v) ≤ 0 by linarith)
    exact (not_lt.mpr neg) (ta.symm ▸ pos)
  have sub : ({i,j} : Finset V) ⊆ a := by rw [ea];grind
  have sub' : ({i,j} : Finset V) ⊆ b := by rw [eb];grind
  have h : x.val ∈ simplex {i,j} := by
    apply shrink_simplex sub hx
    intro k hk
    by_cases eq : k=u
    · rw [eq,zero]
    · exact hx.2.1 k (by rw [ea];grind)
  exact g.face_inj hb nb (simplex_subset sub' h) hy e

theorem Valid.positive (h : Valid D p) (g : Polygon D) (nf : ∀ a ∈ D, ¬ Flat p a) :
    Positive D p := by
  obtain ⟨O,o⟩ := h
  rintro ⟨a,ha⟩ ⟨b,hb⟩ adj x hx y hy e
  by_cases ne : a=b
  · subst b
    exact g.face_inj ha (nf _ ha) hx hy e
  obtain ⟨s,cs,sa,sb⟩ := adj.resolve_left ne
  obtain ⟨i,j,_,es⟩ := card_eq_two.mp cs
  obtain ⟨u,_,ua⟩ := exists_eq_insert_iff.mpr
    (show s ⊆ a ∧ s.card+1=a.card from ⟨sa,by rw [cs,g.card _ ha]⟩)
  obtain ⟨v,_,vb⟩ := exists_eq_insert_iff.mpr
    (show s ⊆ b ∧ s.card+1=b.card from ⟨sb,by rw [cs,g.card _ hb]⟩)
  have ea : a={i,j,u} := by rw [← ua,es];ext;simp;grind
  have eb : b={i,j,v} := by rw [← vb,es];ext;simp;grind
  rcases o.pair g ha hb ne ea eb with ⟨_,_,qa,qb⟩|⟨_,_,qa,qb⟩
  · exact g.transverse ha hb (nf _ ha) (nf _ hb) ea eb qa qb hx hy e
  · exact (g.transverse hb ha (nf _ hb) (nf _ ha) eb ea qb qa hy hx e.symm).symm

end Oct.Marked
