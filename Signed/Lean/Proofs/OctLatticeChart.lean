import OctLatticePatch
import OctLatticeSupport

/-!
Coordinates and the wedge, direction and normal conditions of the finite checker.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

theorem phase_small {s : ℝ} (h : 0 ≤ s ∧ s ≤ 1) : Small (phase s) := by
  unfold Small phase
  exact ⟨div_nonneg (mul_nonneg q_nn h.1) (by norm_num),
    by linarith [mul_le_mul_of_nonneg_left h.2 q_nn]⟩

theorem Hex.side {d : Disk.Idx} (h : Hex d.a d.b) : ∃ i < 6, d = Disk.side i := by
  obtain ⟨a,b⟩ := d
  change Hex a b at h
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩
  · exact ⟨5,by decide,rfl⟩

theorem side_point (a b : ℝ × ℝ) {i : ℕ} (hi : i < 6) :
    indexPoint a b (Disk.side i).a (Disk.side i).b = spoke a b i := by
  rcases six_cases hi with (rfl|rfl|rfl|rfl|rfl|rfl) <;>
    simp [Disk.side,indexPoint,spoke,sub_eq_add_neg,add_comm]

/-- The pressure direction tabulated by the checker is the unique dual
support on the actual displacement, including the coefficient scale 40. -/
theorem side_heading {s : ℝ} (hs : 0 < s ∧ s ≤ 1) (k : ℕ) {i : ℕ} (hi : i < 6) :
    UniqueSupport (Bridge.normVec r (Disk.heading (Disk.sect k i))).val
      (Bridge.ev r s (Disk.point k (Disk.side i))).val := by
  rw [frame_point,side_point _ _ hi]
  have hp := phase_small ⟨hs.1.le,hs.2⟩
  have hu : 0 < phase s := div_pos (mul_pos q_pos hs.1) (by norm_num)
  exact ((rotated_sector hp hu k hi).smul (by norm_num : (0:ℝ)<40)).unique
    (by unfold Disk.sect; omega)

variable {ι : Type*} {E : ι → ι → Prop} {i : ι} {p : ι → ℝ × ℝ}

def Chart.label (c : Chart E p i) (x : ι) : Disk.Idx :=
  ⟨(c.idx x).1,(c.idx x).2⟩

def Chart.pos (c : Chart E p i) (x : ι) : ℝ × ℝ :=
  reflect c.reversed (p x-p i)

theorem Chart.loc (c : Chart E p i) (x : ι) :
    c.pos x = spin (c.run%4)
      (indexPoint (A (phase c.s)) (B (phase c.s)) (c.label x).a (c.label x).b) :=
  c.location x

theorem Chart.eval (c : Chart E p i) (x : ι) :
    (Bridge.ev r c.s (Disk.point c.run (c.label x))).val = (40:ℝ) • c.pos x := by
  rw [frame_point,c.loc]

theorem Chart.adj (c : Chart E p i) {x y : ι} (h : E x y) :
    Bridge.Adjacent (c.label x) (c.label y) :=
  Hex.side (d:=(c.label y).sub (c.label x)) (c.step x y h)

theorem Chart.delta (c : Chart E p i) (x y : ι) :
    c.pos y - c.pos x = spin (c.run%4)
      (indexPoint (A (phase c.s)) (B (phase c.s))
        ((c.label y).sub (c.label x)).a ((c.label y).sub (c.label x)).b) := by
  rw [c.loc,c.loc,← spin_sub,← index_sub]
  rfl

private theorem wedge_le {v w : Disk.Idx} (h : Hex v.a v.b) (h' : Hex w.a w.b) :
    Bridge.wedge v w ≤ 1 := by
  obtain ⟨m,hm,rfl⟩ := h.side
  obtain ⟨n,hn,rfl⟩ := h'.side
  rcases six_cases hm with (rfl|rfl|rfl|rfl|rfl|rfl) <;>
    rcases six_cases hn with (rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem wedge_det (a b : ℝ × ℝ) (v w : Disk.Idx) :
    det (indexPoint a b v.a v.b) (indexPoint a b w.a w.b) =
      (Bridge.wedge v w : ℝ) * det a b := by
  simp [Bridge.wedge,indexPoint,det]
  ring

/-- The integer signed-area condition required by a positively oriented mesh. -/
theorem Chart.wedge (c : Chart E p i) {x y z : ι}
    (h : E x y) (g : E x z) (hp : 0 < det (c.pos y-c.pos x) (c.pos z-c.pos x)) :
    Bridge.wedge ((c.label y).sub (c.label x)) ((c.label z).sub (c.label x)) = 1 := by
  let a := (c.label y).sub (c.label x)
  let b := (c.label z).sub (c.label x)
  have hm : Bridge.wedge a b ≤ 1 := wedge_le (v:=a) (w:=b) (c.step x y h) (c.step x z g)
  rw [c.delta,c.delta,spin_det,wedge_det] at hp
  have hd := low_pos (phase_small c.bounds).low
  have hl : (0:ℝ) < (Bridge.wedge a b:ℝ) := pos_of_mul_pos_left hp hd.le
  have hz : 0 < Bridge.wedge a b := by exact_mod_cast hl
  change Bridge.wedge a b = 1
  omega

theorem Chart.code (c : Chart E p i) {x y : ι} (h : E x y) :
    let j := Bridge.stepCode ((c.label y).sub (c.label x))
    j < 6 ∧ c.pos y - c.pos x = spin (c.run%4)
      (spoke (A (phase c.s)) (B (phase c.s)) j) := by
  obtain ⟨j,hj,he⟩ := c.adj h
  dsimp only
  rw [c.delta,he,(Bridge.code_spec hj).1,side_point _ _ hj]
  exact ⟨hj,rfl⟩

theorem Chart.heading (c : Chart E p i) {x y : ι} (h : E x y) (hr : 4 ≤ c.run) :
    let g := Disk.sect c.run (Bridge.stepCode ((c.label y).sub (c.label x)))
    InSector g (c.pos y - c.pos x) ∧
      UniqueSupport (Bridge.normVec r (Disk.heading g)).val (c.pos y - c.pos x) := by
  have hs : 0 < c.s := lt_of_le_of_ne c.bounds.1
    (fun he => (not_lt.mpr hr) (c.mode.mpr he.symm))
  have hp : 0 < phase c.s := div_pos (mul_pos q_pos hs) (by norm_num)
  obtain ⟨hj,he⟩ := c.code h
  have hh := rotated_sector (phase_small c.bounds) hp c.run hj
  rw [← he] at hh
  exact ⟨hh,hh.unique (by unfold Disk.sect; omega)⟩

end
end Oct.Lattice
