import MotionAxis

/-! Two distinct incident triangles with injective joint development
put their vertices on opposite sides. The proof uses only positive
barycentric coordinates and a common perpendicular coordinate. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth
namespace Oct.Motion.Mesh

variable {V : Type} [DecidableEq V] (T : Mesh V)
  (p : V → XY) {f g : Face T.faces} {x y : T.Pt} {i j : V}

theorem blend {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (a : x ∈ panel T.faces f)
    (b : y ∈ panel T.faces f) :
    ∃ z ∈ panel T.faces f, z.val = mix t x.val y.val ∧
      T.coords p z = mix t (T.coords p x) (T.coords p y) := by
  let w := mix t x.val y.val
  have hw : w ∈ simplex f.val := by
    refine ⟨fun k => add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (a.1 k))
      (mul_nonneg ht (b.1 k)), fun k hk => ?_, ?_⟩
    · simp [w, mix, a.2.1 k hk, b.2.1 k hk]
    · simp only [w, mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, a.2.2, b.2.2]
      ring
  refine ⟨⟨w,f.val,f.property,hw⟩,hw,rfl,?_⟩
  change ∑ k ∈ vertices T.faces, w k • p k =
    (1-t) • (∑ k ∈ vertices T.faces, x.val k • p k) +
    t • (∑ k ∈ vertices T.faces, y.val k • p k)
  simp only [w, mix, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_eq_mul, mul_smul]

theorem shared {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (ia : i ∈ f.val) (ja : j ∈ f.val) (ib : i ∈ g.val) (jb : j ∈ g.val) :
    ∃ z ∈ panel T.faces f, z ∈ panel T.faces g ∧ T.coords p z = mix t (p i) (p j) := by
  obtain ⟨z,ha,hv,he⟩ := T.blend p ht hu
    (show T.atLabel i ∈ panel T.faces f from dirac_mem ia)
    (show T.atLabel j ∈ panel T.faces f from dirac_mem ja)
  obtain ⟨u,hb,hw,_⟩ := T.blend p ht hu
    (show T.atLabel i ∈ panel T.faces g from dirac_mem ib)
    (show T.atLabel j ∈ panel T.faces g from dirac_mem jb)
  have eq : u = z := Subtype.ext (hw.trans hv.symm)
  exact ⟨z,ha,eq ▸ hb,by simpa using he⟩

theorem two_positive (m : T.Pt) (h : ∀ i, m ≠ T.atLabel i) :
    ∃ i j : V, i ≠ j ∧ 0 < m.val i ∧ 0 < m.val j := by
  obtain ⟨a,_,w⟩ := m.property
  have hi : ∃ i, 0 < m.val i := by
    by_contra! hn
    have e := Finset.sum_nonpos (s:=a) (fun i _ => hn i)
    rw [w.2.2] at e
    linarith
  obtain ⟨i,hi⟩ := hi
  by_contra hx
  have only (j : V) (hj : j ≠ i) : m.val j = 0 :=
    le_antisymm (le_of_not_gt (fun h => hx ⟨i,j,hj.symm,hi,h⟩)) (w.1 j)
  have eq : m.val i = 1 := by
    have hh : i ∈ a := by
      by_contra hi'
      exact hi.ne (w.2.1 i hi').symm
    calc
      _ = ∑ j ∈ a, m.val j :=
        (Finset.sum_eq_single_of_mem i hh (fun j _ ne => only j ne)).symm
      _ = 1 := w.2.2
  apply h i
  apply Subtype.ext
  funext j
  change m.val j = dirac i j
  by_cases hji : j = i
  · subst j; simpa [dirac] using eq
  · simpa [dirac,hji] using only j hji

theorem pos_mem (ha : x ∈ panel T.faces f) (h : 0 < x.val i) : i ∈ f.val :=
  Classical.byContradiction fun hn => h.ne (ha.2.1 _ hn).symm

/-- A pair of adjacent distinct triangles has exactly the common edge
as its intersection, expressed in barycentric coordinates. -/
theorem side_coords (hfg : f ≠ g) (hij : i ≠ j)
    (ia : i ∈ f.val) (ja : j ∈ f.val) (ib : i ∈ g.val) (jb : j ∈ g.val)
    (ha : x ∈ panel T.faces f) (hb : x ∈ panel T.faces g) :
    x.val i + x.val j = 1 ∧ T.coords p x = mix (x.val j) (p i) (p j) := by
  have only (k : V) (hk : k ∉ ({i,j} : Finset V)) : x.val k = 0 := by
    by_contra he
    have pos := lt_of_le_of_ne (ha.1 k) (Ne.symm he)
    have hsize : ({k,i,j} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem hk]
      simp [hij]
    have eq (d : Face T.faces) (hi : i ∈ d.val) (hj : j ∈ d.val)
        (hw : x ∈ panel T.faces d) : ({k,i,j} : Finset V) = d.val :=
      Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (T.pos_mem hw pos) (Finset.insert_subset hi
          (Finset.singleton_subset_iff.mpr hj))) (by rw [hsize, T.polygon.card _ d.property])
    exact hfg (Subtype.ext ((eq _ ia ja ha).symm.trans (eq _ ib jb hb)))
  have sum : x.val i + x.val j = 1 := by
    have he := Finset.sum_subset
      (show ({i,j} : Finset V) ⊆ f.val from
        Finset.insert_subset ia (Finset.singleton_subset_iff.mpr ja))
      (f := x.val) (fun k _ hk => only k hk)
    simpa [hij] using he.trans ha.2.2
  have he := Finset.sum_subset
    (show ({i,j} : Finset V) ⊆ vertices T.faces from
      Finset.insert_subset (T.full i) (Finset.singleton_subset_iff.mpr (T.full j)))
    (f := fun k => x.val k • p k) (fun k _ hk => by rw [only k hk,zero_smul])
  refine ⟨sum, ?_⟩
  change ∑ k ∈ vertices T.faces, x.val k • p k = _
  rw [← he]
  simp [hij,mix,show 1 - x.val j = x.val i by linarith]

theorem opposite (hp : Positive T.faces (placement p)) (hfg : f ≠ g) (hij : i ≠ j)
    (ia : i ∈ f.val) (ja : j ∈ f.val) (ib : i ∈ g.val) (jb : j ∈ g.val)
    (ha : x ∈ panel T.faces f) (hb : y ∈ panel T.faces g)
    (q : Axis (p i) (p j))
    (hx : q.along (T.coords p x) ∈ Set.Icc (0:ℝ) 1)
    (hy : q.along (T.coords p y) ∈ Set.Icc (0:ℝ) 1) :
    q.height (T.coords p x) * q.height (T.coords p y) ≤ 0 := by
  by_contra! h
  obtain ⟨t,ht,hu,e,off⟩ := q.overlap h
  obtain ⟨a,_,ka,ea⟩ := T.shared p hx.1 hx.2 ia ja ib jb
  obtain ⟨b,kb,_,eb⟩ := T.shared p hy.1 hy.2 ia ja ib jb
  obtain ⟨u,ku,_,eu⟩ := T.blend p ht hu ha kb
  obtain ⟨v,kv,_,ev⟩ := T.blend p ht hu ka hb
  rw [eb] at eu
  rw [ea] at ev
  have adj : Adjacent f.val g.val := Or.inr ⟨{i,j}, by simp [hij],
    Finset.insert_subset ia (Finset.singleton_subset_iff.mpr ja),
    Finset.insert_subset ib (Finset.singleton_subset_iff.mpr jb)⟩
  have huv : u = v := hp f g adj _ ku _ kv (Plane.ext ((eu.trans e).trans ev.symm))
  have he := (T.side_coords p hfg hij ia ja ib jb ku (huv.symm ▸ kv)).2
  apply off
  rw [← eu, he, q.foot_height]

end Oct.Motion.Mesh
