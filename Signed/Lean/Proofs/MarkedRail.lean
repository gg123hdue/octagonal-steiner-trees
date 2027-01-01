import MarkedStellar
import MarkedSegment
import OctComparison

/-!
Subdividing a closed triangle at an interior point of a side does not
change its intrinsic metric, including when the opposite vertex lies on
the same line. The lift is by interpolation of old weights. It works for
every cost additive along straight lines, in particular the octagonal
norm and all the rounded comparison norms.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked

variable {V E : Type*} [DecidableEq V] [PseudoMetricSpace E] {T : Complex V}
  {a s : Finset V} {v : V} {p : V → Plane} {w : V → ℝ} {f : Plane → E}

def Rail (f : Plane → E) : Prop := ∀ x y : Plane, ∀ t u : ℝ, 0 ≤ t → t < u → u ≤ 1 →
  dist (f x) (f (line x y u)) = dist (f x) (f (line x y t)) +
    dist (f (line x y t)) (f (line x y u))

theorem rail_id : Rail id := fun x y _ _ ht tu _ => (line_add x y ht tu).symm

theorem rail_rounded (n : ℕ) : Rail (Rounded.ofPlane n) := by
  intro x y t u ht tu _
  let g := Rounded.ofPlane n
  have along (a b : ℝ) : dist (g (line x y a)) (g (line x y b)) =
      |a-b| * dist (g x) (g y) := by
    rw [dist_comm (g x) (g y)]
    unfold g
    rw [Rounded.dist_def,Rounded.dist_def]
    dsimp only [line]
    rw [add_sub_add_left_eq_sub,← sub_smul,Smooth.G_smul]
  have first (b : ℝ) (hb : 0 ≤ b) :
      dist (g x) (g (line x y b)) = b * dist (g x) (g y) := by
    have h := along 0 b
    rwa [line_zero,zero_sub,abs_neg,abs_of_nonneg hb] at h
  rw [first u (ht.trans tu.le),first t ht,along,abs_of_neg (sub_neg.mpr tu)]
  ring

def chordal (T : Complex V) (p : V → Plane) (f : Plane → E) : Prop :=
  ∀ x y : Point T, ∃ l, Route (panel T) (f ∘ develop T p) x y l
    (dist (f (develop T p x)) (f (develop T p y)))

def blend (x y : V → ℝ) (t : ℝ) := fun i => (1-t)*x i + t*y i

omit [DecidableEq V] in
theorem blend_simplex {x y : V → ℝ} (hx : x ∈ simplex a) (hy : y ∈ simplex a)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : blend x y t ∈ simplex a := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hx.1 _))
    (mul_nonneg ht.1 (hy.1 _)),?_,?_⟩
  · intro i hi
    simp [blend,hx.2.1 _ hi,hy.2.1 _ hi]
  · simp only [blend,Finset.sum_add_distrib,← Finset.mul_sum,hx.2.2,hy.2.2]
    ring

omit [DecidableEq V] in
theorem evaluate_blend (p : V → Plane) (a : Finset V) (x y : V → ℝ) (t : ℝ) :
    evaluate p a (blend x y t) = line (evaluate p a x) (evaluate p a y) t := by
  apply Plane.ext
  simp only [evaluate,line,blend,add_smul,mul_smul,Finset.sum_add_distrib,
    ← Finset.smul_sum]
  rw [sub_smul,one_smul,smul_sub]
  abel

theorem merge_continuous (v : V) (w : V → ℝ) : Continuous (merge v w) := by
  apply continuous_pi
  intro i
  by_cases hi : i=v
  · simp only [merge,hi,ite_true]
    exact continuous_const
  · simp only [merge,ite_eq_right hi]
    exact (continuous_apply _).add ((continuous_apply _).mul continuous_const)

theorem Stellar.unique (h : Stellar T p s v w) {x y : Point (splitAt T s v)}
    (eq : merge v w x.val = merge v w y.val) : x=y := by
  have ev := le_antisymm (h.share_le eq) (h.share_le eq.symm)
  apply Subtype.ext
  funext i
  by_cases hi : i=v
  · rw [hi,ev]
  · have e := congrFun eq i
    simp only [merge,ite_eq_right hi,ev,add_left_inj] at e
    exact e

omit [DecidableEq V] in
theorem singleton_simplex {x : V → ℝ} (hx : x ∈ realization {a}) : x ∈ simplex a := by
  obtain ⟨b,hb,hx⟩ := hx
  rwa [Finset.mem_singleton.mp hb] at hx

theorem Stellar.single_value (h : Stellar {a} p s v w) (x : Point (splitAt {a} s v)) :
    evaluate p a (merge v w x.val) = develop (splitAt {a} s v) p x := by
  simpa [vertices,develop] using h.value x.val

theorem Stellar.chord (h : Stellar {a} p s v w) (rail : Rail f) :
    chordal (splitAt {a} s v) p f := by
  intro x y
  let D := splitAt {a} s v
  let X := merge v w x.val
  let Y := merge v w y.val
  let q := blend X Y
  let C := fun i : Face D => q ⁻¹' (merge v w '' simplex i.val)
  have cont : Continuous q := by
    apply continuous_pi
    intro i
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have closed (i : Face D) : IsClosed (C i) :=
    ((compact_simplex i.val).image (merge_continuous v w)).isClosed.preimage cont
  have cover (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ∃ i, t ∈ C i := by
    have sub : s ⊆ a := by simpa [vertices] using h.sub
    obtain ⟨z,eq⟩ := h.represent (Finset.mem_singleton_self _) sub
      (blend_simplex (singleton_simplex (h.old x)) (singleton_simplex (h.old y)) ht)
    obtain ⟨b,hb,hz⟩ := z.property
    exact ⟨⟨b,hb⟩,z.val,hz,eq⟩
  let g := develop D p
  let P := fun t => ∀ z : Point D, merge v w z.val = q t →
    ∃ l, Route (panel D) (f ∘ g) x z l (dist (f (g x)) (f (g z)))
  have val (z : Point D) (t : ℝ) (eq : merge v w z.val = q t) :
      g z = line (g x) (g y) t := by
    rw [show g z = evaluate p a (merge v w z.val) from (h.single_value z).symm,eq]
    unfold q X Y
    rw [evaluate_blend,h.single_value,h.single_value]
  have zs : P 0 := by
    intro z eq
    have e : z=x := h.unique (by rw [eq];funext i;simp [q,blend,X])
    subst z
    rw [dist_self]
    exact ⟨[],.nil _⟩
  have step : P 1 := by
    apply across_interval C closed cover P zs
    intro t u ht tu up i it iu pt z eq
    obtain ⟨b,hb,eb⟩ := it
    obtain ⟨c,hc,ec⟩ := iu
    let r : Point D := ⟨b,i.val,i.property,hb⟩
    have same : z = (⟨c,i.val,i.property,hc⟩ : Point D) := h.unique (eq.trans ec.symm)
    have hz : z ∈ panel D i := same.symm ▸ (show (⟨c,i.val,i.property,hc⟩ : Point D) ∈
      panel D i from hc)
    obtain ⟨l,k⟩ := pt r eb
    have tail := Route.one (face:=panel D) (dev:=f ∘ g) (x:=r) (y:=z) i hb hz
    have sum : dist (f (g x)) (f (g z)) = dist (f (g x)) (f (g r)) +
        dist ((f ∘ g) r) ((f ∘ g) z) := by
      simp only [Function.comp_apply,val r t eb,val z u eq]
      exact rail _ _ t u ht tu up
    rw [sum]
    exact ⟨_,k.append tail⟩
  exact step y (by funext i; simp [q,blend,Y])

end Oct.Marked
