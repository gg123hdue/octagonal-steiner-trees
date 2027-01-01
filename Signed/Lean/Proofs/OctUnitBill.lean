import OctCommon

/-! Fixed coloured trees on weak octagonal disks. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

variable [Fintype M] [DecidableEq M] [Fintype J]

omit [DecidableEq M] in
theorem cardinal (T : Mesh V) (a : Option M ↪ V) :
    (anchors T a).card = Fintype.card M + 1 := by
  rw [←home_eq,card_image_of_injective _ (markedHome T a).injective,card_univ,Fintype.card_option]

omit [DecidableEq M] in
theorem six (f : Frozen A T a p s l Y)
    (h : 1 ≤ Oct.alpha * plain T.faces (anchors T a) p) (small : Fintype.card M ≤ 5) :
    Fintype.card M = 5 := by
  by_contra e
  obtain ⟨b,hb,low⟩ := Margin.five
  have size : (anchors T a).card ≤ 5 := by rw [cardinal];omega
  have g := low T.polygon f.valid size
  have pr := pos_of_mul_pos_right (zero_lt_one.trans_le h) alpha_pos.le
  have k := mul_lt_mul_of_pos_right hb pr
  exact (k.trans_le (g.trans f.cost_le)).not_ge h

section
variable {U₀ : Mesh (Space M 0)} {u : Space M 0 → XY}

def allMarks (U : Mesh (Space M 0)) : Option M ≃ Label U.faces :=
  Equiv.ofBijective (markedHome U (marks M 0)) ⟨(markedHome U (marks M 0)).injective, by
    rintro ⟨i,hi⟩
    cases i with
    | inl i => exact ⟨i,rfl⟩
    | inr k => exact Fin.elim0 k⟩

theorem anchors_all (U : Mesh (Space M 0)) : anchors U (marks M 0) = univ := by
  rw [←home_eq]
  exact image_univ_of_surjective (allMarks U).surjective

theorem full_price (h : Perfect A U₀ (marks M 0) u) :
    Oct.alpha * plain U₀.faces univ (factor M • u) = factor M := by
  let f := U₀.idx (.inl none)
  have eq := Bridge.RealGeometry.polygon_price U₀.polygon h.2.1
    (show (univ : Finset (Label U₀.faces)).Nonempty from ⟨f,mem_univ _⟩)
  have size := cardinal U₀ (marks M 0)
  rw [anchors_all] at size
  change plain U₀.faces univ (factor M • u) = _ at eq
  rw [eq,size,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

theorem full_cost (h : Perfect A U₀ (marks M 0) u) (many : 2 ≤ Fintype.card M) :
    cost U₀.faces univ (factor M • u) = factor M := by
  obtain ⟨s,l,Y,_,f⟩ := h.2.2.2.2
  have c := (f.equality h.2.2.2.1).1
  rw [anchors_all] at c
  have g : Dilate (factor M) u (factor M • u) := ⟨0,fun _ => by rw [sub_zero];rfl⟩
  rw [g.cost_eq (factor_pos many) U₀.polygon,c,mul_one]

theorem bill_optimal (h : Perfect A U₀ (marks M 0) u) (many : 2 ≤ Fintype.card M) :
    Optimum U₀ (factor M • u) := by
  apply Optimum.of_valid
  intro v hv
  have g : Oct.alpha * plain U₀.faces univ v ≤ cost U₀.faces univ v :=
    Oct.marked_disk U₀.polygon hv _
  rw [(full_cost h many).trans (full_price h).symm,mul_comm Oct.alpha,mul_assoc]
  exact mul_le_mul_of_nonneg_left g (mass_nonneg (plain_ultra U₀.polygon _) univ)

end
end Oct.FixedType
