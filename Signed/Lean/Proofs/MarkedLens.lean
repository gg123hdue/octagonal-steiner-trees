import MarkedPaid

/-! At a normalized equality witness every label encountered by the
network is a terminal in the zero-distance quotient. In particular no
such label can occur in the open interior of a positive arm. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.MST
open scoped Classical
variable {V M J : Type} [DecidableEq V] {D : Complex V} {p : V → XY}

theorem Solid.bott_zero (g : Solid D (dev p)) {x y : Label D}
    (h : bottle (labelDist D (dev p)) x y ≤ 0) : labelDist D (dev p) x y ≤ 0 := by
  have path := (bottle_iff (le_refl (0:ℝ))).mp h
  clear h
  unfold Reach at path
  induction path with
  | refl => exact (g.travel.refl _).le
  | @tail b c _ step prev =>
    exact (g.travel.tri _ (asPoint _ b) _).trans (add_nonpos prev step)

variable [Fintype M] [Fintype J] {A : Tree M J} {a : Option M → Label D}
  {s : ℝ} {l : M ⊕ J → ℝ} {f : Tree.Node M J → Point D}

theorem Earned.hit (w : Earned A D a p s l) (g : Safe D p)
    (u : Carried A D a p s l f) (z : Label D) {K : List (Point D × Point D)}
    (budget : weight (pathDist D (dev p)) K ≤ 1)
    (reach : ∀ v, Linked K (asPoint D z) (f v)) :
    ∃ i, labelDist D (dev p) z (a i) ≤ 0 := by
  by_contra! no
  have ne : (stamp a).Nonempty := ⟨a none,mem_image_of_mem _ (mem_univ none)⟩
  have gain : plain D (stamp a) p < plain D (insert z (stamp a)) p := by
    apply mark_strict (bottle_ultra (g.solid.wire_sym id)) ne
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact lt_of_not_ge fun he => (no i).not_ge (Solid.bott_zero g.solid he)
  have impossible := (w.value.trans_lt (mul_lt_mul_of_pos_left gain alpha_pos)).trans_le
    (g.bound _)
  refine impossible.not_ge ((steiner_le g.solid.travel ?_).trans budget)
  have chain (x) (hx : x ∈ (insert z (stamp a)).image (asPoint D)) :
      Linked K (asPoint D z) x := by
    rw [image_insert,u.images] at hx
    rcases mem_insert.mp hx with rfl|hx
    · exact Linked.self _ _
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact reach _
  exact fun x hx y hy => (chain x hx).symm.trans (chain y hy)

theorem Earned.fork_off (w : Earned A D a p s l) (g : Safe D p)
    (u : Carried A D a p s l f) (tips : Tips A l) (z : Label D) (j : J) :
    0 < pathDist D (dev p) (f (joint j)) (asPoint D z) := by
  by_contra! zero
  let x := f (joint j)
  let y := asPoint D z
  let K := (x,y)::A.net f
  have budget : weight (pathDist D (dev p)) K ≤ 1 := by
    rw [weight_cons,w.paid g u];exact add_le_of_nonpos_left zero
  have link (v) : Linked K y (f v) := by
    have b : Linked K x y := linked_edge List.mem_cons_self
    exact b.symm.trans (((A.connected f (joint j)).symm.trans (A.connected f v)).mono
      fun _ he => List.mem_cons_of_mem _ he)
  obtain ⟨i,free⟩ := w.hit g u z budget link
  have pos := w.tip_away g u tips i (joint j) (label_is_not_joint i j).symm
  rw [g.solid.travel.sym] at pos
  exact pos.not_ge ((g.solid.travel.tri _ _ _).trans (add_nonpos zero free))

theorem Earned.edge_hit (w : Earned A D a p s l) (g : Safe D p)
    (u : Carried A D a p s l f) (z : Label D) (e : M ⊕ J)
    (on : pathDist D (dev p) (f (A.parent e)) (asPoint D z) +
      pathDist D (dev p) (asPoint D z) (f (some e)) ≤
      pathDist D (dev p) (f (A.parent e)) (f (some e))) :
    ∃ i, labelDist D (dev p) z (a i) ≤ 0 := by
  let x := f (A.parent e)
  let y := f (some e)
  let v := asPoint D z
  let k := (A.net f).erase (x,y)
  have perm : (A.net f).Perm ((x,y)::k) :=
    List.perm_cons_erase (List.mem_map.mpr ⟨e,by simp,rfl⟩)
  let Q := (x,v)::(v,y)::k
  have least := ((w.min g u).perm perm).subdivide (z:=v) on
  have amount : weight (pathDist D (dev p)) Q ≤ 1 := least.minimum.trans (w.cost_le g.solid)
  apply w.hit g u z amount
  intro n
  have link : Linked (A.net f) x (f n) :=
    (A.connected f (A.parent e)).symm.trans (A.connected f n)
  have xv : Linked Q x v := linked_edge List.mem_cons_self
  apply xv.symm.trans
  intro P hp
  apply link P
  intro u hu
  rcases List.mem_cons.mp (perm.mem_iff.mp hu) with rfl|ht
  · exact (xv P hp).trans (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))

theorem Earned.no_cross (w : Earned A D a p s l) (g : Safe D p)
    (u : Carried A D a p s l f) (z : Label D) (e : M ⊕ J)
    (left : 0 < pathDist D (dev p) (f (A.parent e)) (asPoint D z))
    (right : 0 < pathDist D (dev p) (asPoint D z) (f (some e)))
    (on : pathDist D (dev p) (f (A.parent e)) (asPoint D z) +
      pathDist D (dev p) (asPoint D z) (f (some e)) ≤
      pathDist D (dev p) (f (A.parent e)) (f (some e))) : False := by
  obtain ⟨i,hi⟩ := w.edge_hit g u z e on
  have link : (f (A.parent e),f (some e)) ∈ A.net f := List.mem_map.mpr ⟨e,by simp,rfl⟩
  have mark : asPoint D (a i) ∈ (stamp a).image (asPoint D) :=
    mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))
  have rev : pathDist D (dev p) (asPoint D (a i)) (asPoint D z) ≤ 0 :=
    (g.solid.travel.sym _ _).trans_le hi
  refine (w.min g u).no_mark link mark ?_ ?_
  · exact (g.solid.travel.tri _ (asPoint D z) _).trans_lt
      ((add_lt_add_of_le_of_lt le_rfl (lt_of_le_of_lt hi right)).trans_le on)
  · exact (g.solid.travel.tri _ (asPoint D z) _).trans_lt
      ((add_lt_add_of_lt_of_le (lt_of_le_of_lt rev left) le_rfl).trans_le on)

end Oct.Marked
