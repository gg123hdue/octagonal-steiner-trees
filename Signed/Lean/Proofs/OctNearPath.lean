import OctOppositeFork

/-! Contacts at distinct nearby sites inherit the same path
inequalities as those at a joint, with a distance error. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z z' : Plane}
    {d e : ℝ} {v w : V} {F G : V → V} {i j : ℕ}

private theorem path_bound {l r : Finset Plane} {p : Plane} {A B : Assembly.Matrix} {Q : List Block}
    (f : Layout l A P) (g : Layout r B Q) (t : Compatible l r p)
    (ha : a ∈ P) (hb : b ∈ Q) (hx : x ∈ a.sites) (hy : y ∈ b.sites)
    (za : z ∈ a.sites) (zb : z' ∈ b.sites) (nx : x ≠ z) (ny : y ≠ z')
    (near : dist z z' < min a.scale b.scale) :
    max a.scale b.scale ≤ dist x y := by
  have lt := lt_min_iff.mp near
  have c := t _ (f.tree.cover.member ha za) _ (g.tree.cover.member hb zb)
  have low := t _ (f.tree.cover.member ha hx) _ (g.tree.cover.member hb hy)
  have u := (ultra l).tri x p z
  have w := (ultra r).tri z' p y
  rw [f.local_level ha hx za nx,(ultra l).symm p z] at u
  rw [g.local_level hb zb hy ny.symm,(ultra r).symm z' p] at w
  apply le_trans _ low
  have a1 : a.scale ≤ level l x p := by
    exact (le_max_iff.mp u).resolve_right (not_le.mpr
      (((le_max_left _ _).trans c).trans_lt lt.1))
  have b1 : b.scale ≤ level r p y := by
    exact (le_max_iff.mp w).resolve_left (not_le.mpr
      (((le_max_right _ _).trans c).trans_lt lt.2))
  exact max_le_max a1 b1

theorem local_pair {A : Assembly.Matrix} (h : Layout s A P)
    (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (za : z ∈ a.sites) (zb : z' ∈ b.sites)
    (hx : x ∈ a.sites) (hy : y ∈ b.sites)
    (nx : x ≠ z) (ny : y ≠ z') (near : dist z z' < min a.scale b.scale) :
    max a.scale b.scale ≤ dist x y := by
  induction h with
  | one c => exact (ne ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm)).elim
  | @join s l r p A B P Q d f g test i j =>
    have k := d.valid f.tracks g.tracks test
    rcases List.mem_append.mp ha with u|u <;> rcases List.mem_append.mp hb with w|w
    · exact i u w
    · exact path_bound f g k u w hx hy za zb nx ny near
    · exact path_bound g f k.flip u w hx hy za zb nx ny near
    exact j u w

theorem near_pair (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (za : z ∈ a.sites) (zb : z' ∈ b.sites) (hx : x ∈ a.sites) (hy : y ∈ b.sites)
    (nx : x ≠ z) (ny : y ≠ z') (near : dist z z' < min a.scale b.scale) :
    max a.scale b.scale ≤ dist x y := by
  obtain ⟨_,_,p,g⟩ := h.decompose
  exact local_pair g (p.mem_iff.mp ha) (p.mem_iff.mp hb) ne za zb hx hy nx ny near

end Oct.Recover
