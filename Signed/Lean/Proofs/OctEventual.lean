import OctUniform

/-! Passing to the limit without assuming that small smoothing indices
are free of singular vertices. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Select
open Oct.Pressure Oct.Smooth Filter Topology

theorem along_witness {α : Type*} [Nonempty α] {P : ℕ → α → Prop}
    (h : ∀ᶠ n in commonLimit, ∃ a, P n a) :
    ∃ a : ℕ → α, ∀ᶠ n in commonLimit, P n (a n) := by
  classical
  choose a ha using (fun n => show ∃ a, (∃ b, P n b) → P n a from by
    by_cases e : ∃ b, P n b
    · exact ⟨_,fun _ => e.choose_spec⟩
    · exact ⟨Classical.arbitrary _,fun he => (e he).elim⟩)
  exact ⟨a,h.mono ha⟩

variable {x y z f g h : ℕ → Vec}
theorem SUnit.eventual (hu : ∀ᶠ i in commonLimit, SUnit i (x i) (f i)) :
    ∃ X F, Tendsto x commonLimit (𝓝 X) ∧ Tendsto f commonLimit (𝓝 F) := by
  obtain ⟨X,hx⟩ := bounded_limit (a:=x) (hu.mono fun i hi => hi.box.1)
  have hk : ∀ᶠ i in commonLimit, kappa i < 2 :=
    (kappa_one.mono_left along_le).eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨F,hf⟩ := bounded_limit (a:=f)
    ((hu.and hk).mono fun _ hi => hi.1.box.2.trans hi.2.le)
  exact ⟨X,F,hx,hf⟩

theorem SStar.eventual (hu : ∀ᶠ i in commonLimit,
    SStar i (x i) (y i) (z i) (f i) (g i) (h i)) :
    ∃ X Y Z, Tendsto x commonLimit (𝓝 X) ∧ Tendsto y commonLimit (𝓝 Y) ∧
      Tendsto z commonLimit (𝓝 Z) ∧ InFrame X Y Z := by
  classical
  obtain ⟨X,F,hx,hf⟩ := SUnit.eventual (hu.mono fun _ hi => hi.fst)
  obtain ⟨Y,G,hy,hg⟩ := SUnit.eventual (hu.mono fun _ hi => hi.snd)
  obtain ⟨Z,H,hz,hh⟩ := SUnit.eventual (hu.mono fun _ hi => hi.trd)
  let P i := SStar i (x i) (y i) (z i) (f i) (g i) (h i)
  obtain ⟨i,hi⟩ := hu.exists
  let a := fun n => if P n then n else i
  have ha : Tendsto a commonLimit commonLimit :=
    tendsto_id.congr' (hu.mono fun n hn => (ite_eq_left (show P n from hn)).symm)
  have hP : ∀ n, P (a n) := by
    intro n
    unfold a
    split
    · assumption
    · exact hi
  have s := SStar.limits (along_id.comp ha) (hx.comp ha) (hy.comp ha)
    (hz.comp ha) (hf.comp ha) (hg.comp ha) (hh.comp ha) hP
  exact ⟨X,Y,Z,hx,hy,hz,s.frame⟩

theorem ray_inj {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Function.Injective (Motion.ray t) := by
  have p := Lattice.u_pos
  have g : -1+(1-Lattice.u)*t < 0 := by
    rcases h0.eq_or_lt with e|e
    · simp [←e]
    nlinarith only [h1,mul_pos p e]
  intro i j he
  have hy := congrArg Prod.snd he
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [Motion.ray] at hy <;> linarith)

theorem Regular.eventual {A : ℕ → Fan} (h : ∀ᶠ n in commonLimit, Regular n (A n)) :
    ∃ (d : Fan) (T : Vec → Vec) (t : ℝ) (σ : Fin 3 → Fin 3),
      Lattice.Move T ∧ 0 ≤ t ∧ t ≤ 1 ∧ Function.Injective σ ∧
      (∀ i, Tendsto (fun n => A n i) commonLimit (𝓝 (d i))) ∧
      ∀ i, T (d i) = Motion.ray t (σ i) := by
  unfold Regular at h
  obtain ⟨f,hf⟩ := along_witness h
  obtain ⟨g,hg⟩ := along_witness hf
  obtain ⟨r,hr⟩ := along_witness hg
  obtain ⟨X,Y,Z,hX,hY,hZ,T,t,hT,a,b,he⟩ := SStar.eventual
    (x:=fun n => A n 0) (y:=fun n => A n 1) (z:=fun n => A n 2) hr
  let d : Fan := ![X,Y,Z]
  have heq : Set.range (T ∘ d) = Set.range (Motion.ray t) := by
    rw [range_eq]
    exact he
  have mem : ∀ i, ∃ j, Motion.ray t j = T (d i) := by
    intro i
    change T (d i) ∈ Set.range (Motion.ray t)
    rw [←heq]
    exact ⟨i,rfl⟩
  choose σ e using mem
  have sur : Function.Surjective σ := by
    intro j
    obtain ⟨i,hi⟩ := (heq.symm ▸ Set.mem_range_self (f:=Motion.ray t) j :
      Motion.ray t j ∈ Set.range (T ∘ d))
    exact ⟨i,ray_inj a b ((e i).trans hi)⟩
  refine ⟨d,T,t,σ,hT,a,b,Finite.injective_iff_surjective.mpr sur,?_,fun i => (e i).symm⟩
  intro i
  fin_cases i
  · exact hX
  · exact hY
  · exact hZ

end Oct.Select
