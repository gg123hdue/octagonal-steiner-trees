import MotionTiltBarrier
import MotionOriginal

/-! Coordinate-preserving nonexpansions between two positive disks.
When one exists in each direction, the two given maps are inverse.
No initial continuity or bijectivity is required. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Filter
open Oct.Extremal (dev)
open scoped Topology
namespace Oct.Motion.Tilt

variable {V : Type} [DecidableEq V] [Fintype V] {T U : Mesh V}
    {p : V → XY} {f : Face T.faces} {x y z : T.Pt}

omit [Fintype V] in
theorem short_in_face (hp : Positive T.faces (dev p)) (hx : x ∈ panel T.faces f)
    {b : V} (hb : b ∈ f.val) (hz : z ∈ panel T.faces f) (zero : z.val b = 0)
    (eq : T.coords p y = T.coords p x) (hit : T.between 0 p (T.atLabel b) y z)
    (short : T.rho 0 p (T.atLabel b) y ≤ T.rho 0 p (T.atLabel b) x) : y = z := by
  by_contra bad
  have inb : T.atLabel b ∈ panel T.faces f := dirac_mem hb
  have ne : T.atLabel b ≠ z := by
    intro e
    rw [← e] at zero
    change dirac b b = 0 at zero
    simp [dirac] at zero
  have lo : 0 < T.rho 0 p (T.atLabel b) z := (T.surface 0 p hp).pos ne
  have hi : 0 < T.rho 0 p z y := (T.surface 0 p hp).pos (Ne.symm bad)
  unfold Mesh.between at hit
  have pos : 0 < T.rho 0 p (T.atLabel b) y := by linarith
  let t := T.rho 0 p (T.atLabel b) z / T.rho 0 p (T.atLabel b) y
  have tpos : 0 < t := div_pos lo pos
  have thi : t < 1 := (div_lt_one pos).mpr (by linarith)
  have mul : T.rho 0 p (T.atLabel b) z = t * T.rho 0 p (T.atLabel b) y :=
    (div_mul_cancel₀ _ pos.ne').symm
  have rem : T.rho 0 p z y = (1-t) * T.rho 0 p (T.atLabel b) y := by linarith
  have line : G 0 (T.coords p (T.atLabel b) - T.coords p y) = T.rho 0 p (T.atLabel b) y := by
    refine le_antisymm (T.rho_lower 0 p _ _) (short.trans_eq ?_)
    rw [T.on_panel 0 p inb hx,eq]
  have ray : T.coords p z - T.coords p (T.atLabel b) =
      t • (T.coords p y - T.coords p (T.atLabel b)) :=
    (T.surface 0 p hp).subpoint line pos tpos thi mul rem
  obtain ⟨u,hu,coords,e⟩ := T.blend p tpos.le thi.le inb hx
  have same : u = z := by
    refine hp f f (Or.inl rfl) u hu z hz (Plane.ext ?_)
    change T.coords p u = T.coords p z
    rw [e,← eq,sub_eq_iff_eq_add.mp ray]
    unfold mix
    module
  rw [← same,coords] at zero
  change (1-t) * dirac b b + t * x.val b = 0 at zero
  simp [dirac] at zero
  nlinarith [hx.1 b]

theorem rigid_self (hp : Positive T.faces (dev p)) (x : T.Pt)
    (eq : T.coords p y = T.coords p x)
    (short : ∀ b, T.rho 0 p (T.atLabel b) y ≤ T.rho 0 p (T.atLabel b) x) : y = x := by
  obtain ⟨f,hf⟩ := panel_cover x
  by_cases hy : y ∈ panel T.faces f
  · exact hp _ _ (Or.inl rfl) y hy x hf (Plane.ext eq)
  obtain ⟨b,hb,z,hz,zero,hit⟩ := separates_face p hy
  exact (hy ((short_in_face hp hf hb hz zero eq hit (short b)).symm ▸ hz)).elim

omit [Fintype V] in
theorem short_continuous (ht : Positive T.faces (dev p)) (hp : Positive U.faces (dev p)) {F : T.Pt → U.Pt}
    (small : ∀ x y, U.rho 0 p (F x) (F y) ≤ T.rho 0 p x y) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply U.oct_tendsto hp
  have h := (T.rho_cont 0 p x).tendsto x
  rw [show T.rho 0 p x x = 0 from ((T.surface 0 p ht).diag _)] at h
  refine squeeze_zero (fun y => (U.polygon.joined _ _ _).nonneg) ?_ h
  intro y
  have k := (U.reaches 0 p (F x) (F y)).rescale (develop U.faces (dev p))
    zero_lt_one (fun a b => by rw [one_mul]; exact N_le_G 0 (U.coords p a - U.coords p b))
  rw [one_mul] at k
  exact k.trans (small _ _)

theorem thread_retile (ht : Positive T.faces (dev p)) (hu : Positive U.faces (dev p))
    (go : Thread T.faces U.faces p) (back : Thread U.faces T.faces p) :
    Nonempty (T.Retile U p) := by
  obtain ⟨F,hf,fc,fs⟩ := go.push
  obtain ⟨G,hg,gc,gs⟩ := back.push
  have fm (i) : F (T.atLabel i) = U.atLabel i := hf (T.idx i)
  have gm (i) : G (U.atLabel i) = T.atLabel i := hg (U.idx i)
  have left (x : T.Pt) : G (F x) = x := by
    refine rigid_self ht x (congrArg Plane.pt ((gc _).trans (fc _))) ?_
    intro b
    calc
      _ = T.rho 0 p (G (U.atLabel b)) (G (F x)) := by rw [gm]
      _ ≤ U.rho 0 p (U.atLabel b) (F x) := gs _ _
      _ = U.rho 0 p (F (T.atLabel b)) (F x) := by rw [fm]
      _ ≤ _ := fs _ _
  have right (x : U.Pt) : F (G x) = x := by
    refine rigid_self hu x (congrArg Plane.pt ((fc _).trans (gc _))) ?_
    intro b
    calc
      _ = U.rho 0 p (F (T.atLabel b)) (F (G x)) := by rw [fm]
      _ ≤ T.rho 0 p (T.atLabel b) (G x) := fs _ _
      _ = T.rho 0 p (G (U.atLabel b)) (G x) := by rw [gm]
      _ ≤ _ := gs _ _
  let e : T.Pt ≃ₜ U.Pt :=
    ⟨⟨F,G,left,right⟩,short_continuous ht hu fs,short_continuous hu ht gs⟩
  exact ⟨e,fm,fun x => congrArg Plane.pt (fc x)⟩

end Oct.Motion.Tilt
