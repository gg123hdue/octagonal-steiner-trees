import OctSelect
/-! Propagation is done for the smooth norms before taking the limit.
Hence a common sign and colour frame is available at every junction,
including the ends of a vanishing connecting edge. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Select
open Oct.Pressure Oct.Smooth Filter Topology

abbrev Fan := Fin 3 → Vec

def Regular (n : ℕ) (D : Fan) : Prop :=
  ∃ f g h, SStar n (D 0) (D 1) (D 2) f g h

variable {n : ℕ} {D B : Fan}

theorem range_eq {α : Type*} (d : Fin 3 → α) :
    Set.range d = {d 0,d 1,d 2} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem Regular.neg (r : Regular n D) : Regular n (-D) := by
  obtain ⟨f,g,h,hx⟩ := r
  exact ⟨_,_,_,hx.neg⟩

theorem Regular.pivot (r : Regular n D) {x : Vec} (hx : x ∈ Set.range D) :
    ∃ y z f g h, SStar n x y z f g h ∧ Set.range D = {x,y,z} := by
  obtain ⟨f,g,h,hs⟩ := r
  rw [range_eq D] at hx ⊢
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨_,_,_,_,_,hs,rfl⟩
  · refine ⟨_,_,_,_,_,hs.rotate,?_⟩
    ext; simp [or_comm,or_left_comm]
  · refine ⟨_,_,_,_,_,hs.rotate.rotate,?_⟩
    ext; simp [or_comm,or_assoc]

theorem Regular.matching (r : Regular n D) (s : Regular n B)
    (he : ∃ i j, D i = -B j) : Set.range B = Set.range (-D) := by
  obtain ⟨i,j,hij⟩ := he
  have hj : B j ∈ Set.range (-D) := ⟨i,by simp [hij]⟩
  obtain ⟨y,z,f,g,h,hs,es⟩ := s.pivot (Set.mem_range_self j)
  obtain ⟨a,b,u,v,w,hr,er⟩ := r.neg.pivot hj
  rcases hs.unique hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [es,er]
  · rw [es,er]
    ext; simp [or_comm]

theorem Regular.select {A : ℕ → Fan} (h : ∀ n, Regular n (A n)) :
    ∃ R : Fan, (∀ i, Tendsto (fun n => A n i) commonLimit (𝓝 (R i))) ∧
      InFrame (R 0) (R 1) (R 2) := by
  unfold Regular at h
  choose f g h' hf using h
  obtain ⟨x,y,z,hx,hy,hz,hv⟩ := SStar.selection
    (x:=fun n => A n 0) (y:=fun n => A n 1) (z:=fun n => A n 2) hf
  refine ⟨![x,y,z],?_,hv⟩
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

theorem range_sub {A B : ℕ → Fan} {C D : Fan}
    (ha : ∀ i, Tendsto (fun n => A n i) commonLimit (𝓝 (C i)))
    (hb : ∀ i, Tendsto (fun n => B n i) commonLimit (𝓝 (D i)))
    (h : ∀ᶠ n in commonLimit, Set.range (A n) ⊆ Set.range (B n)) :
    Set.range C ⊆ Set.range D := by
  rintro _ ⟨i,rfl⟩
  have he : ∀ᶠ n in commonLimit, ∃ j, B n j = A n i :=
    h.mono fun _ hn => hn (Set.mem_range_self i)
  obtain ⟨j,hj⟩ := select_finite he
  exact ⟨j,tendsto_nhds_unique (hb j) ((ha i).congr' (hj.mono fun _ e => e.symm))⟩

theorem matched_limit {A B : ℕ → Fan} {C D : Fan}
    (ha : ∀ i, Tendsto (fun n => A n i) commonLimit (𝓝 (C i)))
    (hb : ∀ i, Tendsto (fun n => B n i) commonLimit (𝓝 (D i)))
    (h : ∀ᶠ n in commonLimit, Set.range (A n) = Set.range (B n)) :
    Set.range C = Set.range D :=
  Set.Subset.antisymm (range_sub ha hb (h.mono fun _ e => e.subset))
    (range_sub hb ha (h.mono fun _ e => e.symm.subset))

theorem moved_flip {D B : Fan} {T : Vec → Vec} (ht : Lattice.Move T)
    (he : Set.range B = Set.range (-D)) {t : ℝ} {b : Bool}
    (h : Set.range (T ∘ D) = Set.range (Lattice.signed b ∘ Motion.ray t)) :
    Set.range (T ∘ B) = Set.range (Lattice.signed (!b) ∘ Motion.ray t) := by
  have neg (u : Vec) : T (-u) = -T u := by
    have h0 : T 0 = 0 := by simpa using ht.sub (0,0) (0,0)
    simpa [h0] using ht.sub 0 u
  rw [Set.range_comp,he]
  have e : -D = Neg.neg ∘ D := rfl
  rw [e,←Set.range_comp]
  have g : T ∘ (Neg.neg ∘ D) = Neg.neg ∘ (T ∘ D) := funext fun i => neg _
  rw [g,Set.range_comp,h,←Set.range_comp]
  apply congrArg Set.range
  funext i
  exact (Lattice.signed_flip _ _).symm

theorem uniform {J : Type*} (E : J → J → Prop) (root : J)
    (conn : ∀ j, Relation.ReflTransGen E root j)
    (A : ℕ → J → Fan) (hr : ∀ n j, Regular n (A n j))
    (share : ∀ n i j, E i j → ∃ a b, A n i a = -A n j b) :
    ∃ (R : J → Fan) (T : Vec → Vec) (t : ℝ), Lattice.Move T ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (∀ j k, Tendsto (fun n => A n j k) commonLimit (𝓝 (R j k))) ∧
      ∀ j, ∃ b, Set.range (T ∘ R j) = Set.range (Lattice.signed b ∘ Motion.ray t) := by
  choose R hR hF using fun j => Regular.select (A:=fun n => A n j) (fun n => hr n j)
  obtain ⟨T,t,hT,ht,ht',he⟩ := hF root
  refine ⟨R,T,t,hT,ht,ht',hR,?_⟩
  intro j
  induction conn j with
  | refl =>
    refine ⟨true,?_⟩
    rw [range_eq (T ∘ R root)]
    exact he
  | @tail i j _ hij ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨!b,moved_flip hT ?_ hb⟩
    exact matched_limit (hR j) (B:=fun n => -A n i) (fun a => (hR i a).neg)
      (Eventually.of_forall fun n => (hr n i).matching (hr n j) (share n i j hij))

end Oct.Select
