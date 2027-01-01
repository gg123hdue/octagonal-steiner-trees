import MarkedReduceFan

/-! Contraction of a boundary zero side. Routes lift with their
prescribed endpoints, including in the presence of two zero fibres.
The quotient may have a redundant segment. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Smooth Oct.Margin
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {A : Tree M J} {p : V → XY} {i j v : V} {t : ℝ} {l : M ⊕ J → ℝ}
  {D L R : Complex V} {a : Option M → Label D}

theorem Weld.test_contract (h : Weld D (dev p) i j v L R) (x y : Point D) :
    gauge (relabel D (fuse i j)) p (fusePoint D h.ne.1 x) (fusePoint D h.ne.1 y) ≤
      gauge D p x y := by
  refine (((h.disk.joined (dev p) x y).changeDev (roundDev D p)).short_map (fusePoint D h.ne.1)
    (f:=panel (relabel D (fuse i j))) (g:=roundDev _ p) ?_).2
  intro s x y hx hy
  have r := Route.one (face:=panel (relabel D (fuse i j))) (dev:=roundDev _ p)
    (x:=fusePoint D h.ne.1 x) (y:=fusePoint D h.ne.1 y)
    ⟨_,mem_image_of_mem _ s.property⟩ (fuse_simplex h.ne.1 hx) (fuse_simplex h.ne.1 hy)
  exact ⟨r.joined, by simpa only [roundDev,Function.comp_apply,fuse_dev h.ne.1 h.zero] using r.bound⟩

theorem Weld.equal_contract (h : Weld D (dev p) i j v L R) (ok : Valid D (dev p))
    (many : 2 ≤ Fintype.card M) (gap : Gap (Fintype.card M))
    (d : Earned A D a p t l) : Reduced A D a p t l := by
  obtain ⟨C,part,k,w⟩ := h.reduced ok
  have g := w.solid k part.solid
  let B := relabel D (fuse i j)
  let u := fuseLabel D i j
  have step (x y : Label D) :
      labelDist D (dev p) x y ≤ labelDist B (dev p) (u x) (u y) := by
    apply (g (asPoint B (u x)) (asPoint B (u y))).lower
    intro l c r
    obtain ⟨_,q⟩ := h.lift_route (f:=id) r (fuse_mark h.ne.1 x) (fuse_mark h.ne.1 y)
    exact q.bound
  have price := price_surjective u (fuse_onto D i j) (h.disk.wire_sym (dev p) id) (g.wire_sym id)
    (fun _ => intrinsic_self _ _ _)
    (fun x y => (h.disk.joined (dev p) (asPoint D x) (asPoint D y)).nonneg)
    step (stamp a)
  obtain ⟨f,tree⟩ := d.witness
  have below : Earned A B (u ∘ a) p t l := by
    refine ⟨⟨_,tree.move (fusePoint D h.ne.1) (fun _ => fuse_mark h.ne.1 _)
      (fun _ => fuse_dev h.ne.1 h.zero _) (fun _ => h.test_contract _ _)⟩,
      d.lo,d.hi,d.nonneg,d.one,d.value.trans (mul_le_mul_of_nonneg_left ?_ alpha_pos.le)⟩
    rw [stamp,image_image] at price
    exact price
  have res := Ready.cover w k part.solid (part.ready many gap) _ below
  refine res.reduce h.count ?_
  choose r eq using fuse_onto D i j
  apply Tracks.back (h.disk.solid _) r
  · intro x y
    have xy := step (r x) (r y)
    simpa only [u,eq] using xy
  intro x
  refine le_antisymm ?_ ((h.disk.travel (dev p)).nn _ _)
  refine (step _ _).trans ?_
  rw [Function.comp_apply,show u (r (u (a x))) = u (a x) from eq _]
  exact (g.travel.refl _).le

end Oct.Marked
