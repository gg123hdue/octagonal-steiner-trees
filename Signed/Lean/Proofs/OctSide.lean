import OctTriad

/-! Classification when a direction is between two adjacent compass
directions. The two other primal directions are forced by strict polar side tests. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Select
open Oct.Lattice
local notation "V" => (ℝ × ℝ)
variable {x y z f g h : V} {T : V → V}

theorem east (hx : Unit x (1,q^2)) : x = (1,0) := by
  have h := hx.value
  simp only [dot,one_mul] at h
  have ht := N_major_x x
  rw [hx.unit] at ht
  have hl : q^2 < q := by nlinarith [q_pos,q_lt]
  have hz : x.2 = 0 := by
    by_contra hn
    have H : q^2*x.2 ≤ q^2*|x.2| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    linarith [le_abs_self x.1,mul_lt_mul_of_pos_right hl (abs_pos.mpr hn)]
  rw [hz,mul_zero,add_zero] at h
  exact Prod.ext h hz

theorem northwest (hx : Unit x (r-2,2*q)) : x = (-u,u) := by
  have hm := hx.moves (swap_move.comp cw_move)
  have ht : ((cw (r-2,2*q)).2,(cw (r-2,2*q)).1) = (1,q^2) := by
    apply Prod.ext <;> simp only [cw,u,q] <;> nlinarith [r_sq]
  change Unit ((cw x).2,(cw x).1) ((cw (r-2,2*q)).2,(cw (r-2,2*q)).1) at hm
  rw [ht] at hm
  have he := east hm
  have hk : cw x = (0,1) := Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  have hp := cw_cw x
  rw [hk] at hp
  have e := congrArg Prod.fst hp
  have d := congrArg Prod.snd hp
  simp only [cw,zero_add,sub_zero,mul_one] at e d
  exact Prod.ext (by simp; linarith) e.symm

def InFrame (x y z : V) : Prop :=
  ∃ (T : V → V) (t : ℝ), Move T ∧ 0 ≤ t ∧ t ≤ 1 ∧
    ({T x,T y,T z} : Set V) = Set.range (Motion.ray t)

theorem frame_set (t : ℝ) :
    Set.range (Motion.ray t) = ({(1,0),(-u,u),Motion.ray t 2} : Set V) := by
  ext p
  simp only [Set.mem_range, Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem InFrame.rotate (h : InFrame x y z) : InFrame y z x := by
  obtain ⟨T,t,hT,a,b,e⟩ := h
  exact ⟨T,t,hT,a,b,by rw [←e];ext; simp [or_comm,or_left_comm]⟩

theorem side_case (s : Tri x y z f g h) (ht : Move T) {p : ℝ} (ex : T x = A p)
    (hp : 0 < p) (hp' : p ≤ r/4) : InFrame x y z := by
  let t := p/u
  have le : t ≤ 1 := (div_le_one u_pos).mpr (by unfold u; linarith [r_nn])
  have e : mirror (T x) = Motion.ray t 2 := by
    rw [ex]
    have hmul : t*u=p := div_mul_cancel₀ _ u_pos.ne'
    apply Prod.ext
    · simp [mirror,A,Motion.ray,hmul]
    · simp [mirror,A,Motion.ray]
      rw [←Motion.q_mul_u]
      linarith [congrArg (fun a => q*a) hmul]
  have w := s.fst.moves ht
  rw [ex] at w
  obtain ⟨a,_,b⟩ := side_anchor ⟨hp.le,hp'⟩ w
  have hf : mirror (T f) = (-q,-1) := by simp [mirror,a,b hp]
  have ftri := s.moves (mirror_move.comp ht)
  change Tri (mirror (T x)) (mirror (T y)) (mirror (T z)) (mirror (T f))
    (mirror (T g)) (mirror (T h)) at ftri
  rw [hf] at ftri
  refine ⟨_,t,mirror_move.comp ht,(div_pos hp u_pos).le,le,?_⟩
  rw [frame_set]
  rcases ftri.force_rigid canonical with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] at ftri
  · rw [e, east ftri.snd, northwest ftri.trd]
    ext; simp [or_comm,or_assoc]
  · rw [e, northwest ftri.snd, east ftri.trd]
    ext; simp [or_comm,or_assoc]

end Oct.Select
