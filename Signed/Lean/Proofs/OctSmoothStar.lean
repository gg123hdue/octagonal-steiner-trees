import OctAxes
/-! Smooth selection with normalized vectors independent of arm lengths. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Select
open Oct.Pressure Oct.Smooth Filter Topology

structure SUnit (n : ℕ) (x f : Vec) : Prop where
  unit : G n x = 1
  bounded : ∀ u, dot f u ≤ G n u
  value : dot f x = 1
variable {x y z x' y' z' f g h f' g' h' : Vec} {n : ℕ}

theorem G_neg (n : ℕ) (x : Vec) : G n (-x) = G n x := by
  simpa using G_smul n (-1) x

def normalize (n : ℕ) (x : Vec) := (G n x)⁻¹ • x

theorem normalize_ne (n : ℕ) (hx : x ≠ 0) : SUnit n (normalize n x) (grad n x) where
  unit := by
    have hp := G_pos n hx
    rw [normalize,G_smul,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  bounded := grad_le n hx
  value := by rw [normalize,dot_smul',grad_eq n hx,inv_mul_cancel₀ (G_pos n hx).ne']

namespace SUnit
theorem neg (hx : SUnit n x f) : SUnit n (-x) (-f) where
  unit := (G_neg n x).trans hx.unit
  bounded u := by
    have h := hx.bounded (-u)
    rwa [show dot f (-u) = dot (-f) u by simp [dot],G_neg] at h
  value := by simpa [dot] using hx.value

theorem nonzero (hx : SUnit n x f) : x ≠ 0 := by
  intro e
  have hv := hx.unit
  rw [e,G_zero] at hv
  norm_num at hv

theorem ray_unique (hx : SUnit n x f) (hy : SUnit n y f) : x=y := by
  by_contra hn
  have hlt := unit_strict n hx.unit hy.unit hn (a:=1/2) (b:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
  have h := (hx.bounded _).trans_lt hlt
  rw [dot_add',dot_smul',dot_smul',hx.value,hy.value] at h
  norm_num at h

theorem force_unique (hx : SUnit n x f) (hy : SUnit n x g) : f=g :=
  (grad_unique n hx.nonzero (hx.value.trans hx.unit.symm) hx.bounded).trans
    (grad_unique n hy.nonzero (hy.value.trans hy.unit.symm) hy.bounded).symm

theorem cross (hx : SUnit n x f) (hy : SUnit n y g) : dot f y ≤ 1 :=
  (hx.bounded y).trans_eq hy.unit

theorem crossneg (hx : SUnit n x f) (hy : SUnit n y g) : -1 ≤ dot f y := by
  have hc := hx.neg.cross hy
  rw [dot_neg] at hc
  linarith
end SUnit

structure SStar (n : ℕ) (x y z f g h : Vec) : Prop where
  fst : SUnit n x f
  snd : SUnit n y g
  trd : SUnit n z h
  sum : f + g + h = 0

namespace SStar
theorem rotate (s : SStar n x y z f g h) : SStar n y z x g h f :=
  ⟨s.snd,s.trd,s.fst,by rw [add_comm (g+h) f,←add_assoc,s.sum]⟩
theorem flip (s : SStar n x y z f g h) : SStar n x z y f h g :=
  ⟨s.fst,s.trd,s.snd,by rw [add_right_comm]; exact s.sum⟩

theorem neg (s : SStar n x y z f g h) : SStar n (-x) (-y) (-z) (-f) (-g) (-h) :=
  ⟨s.fst.neg,s.snd.neg,s.trd.neg,by rw [←neg_add,←neg_add,s.sum,neg_zero]⟩

theorem below (s : SStar n x y z f g h) : dot f y < 0 := by
  by_contra! hn
  have e : dot f y + dot g y + dot h y = 0 := by
    rw [←dot_add,←dot_add,s.sum,dot_zero]
  have hn' : dot (-h) y = 1 := by
    rw [dot_neg]
    linarith [s.snd.value,s.trd.crossneg s.snd]
  have k : SUnit n y (-h) := ⟨s.snd.unit,s.trd.neg.bounded,hn'⟩
  have hh := s.snd.force_unique k
  have he := s.sum
  rw [hh,add_assoc,neg_add_cancel,add_zero] at he
  have hz := s.fst.value
  rw [he,dot_zero] at hz
  norm_num at hz

theorem narrow (s : SStar n x y z f g h) : -1 < dot f y ∧ dot f y < 0 := by
  have e : dot f y + dot g y + dot h y = 0 := by
    rw [←dot_add,←dot_add,s.sum,dot_zero]
  exact ⟨by linarith [s.snd.value,s.rotate.rotate.flip.below],s.below⟩

theorem fork (s : SStar n x y z f g h) : Fork f g h y z :=
  ⟨s.sum,s.snd.value,s.trd.value,s.narrow,s.flip.narrow⟩

theorem unique (s : SStar n x y z f g h) (t : SStar n x y' z' f' g' h') :
    (y=y' ∧ z=z') ∨ (y=z' ∧ z=y') := by
  obtain rfl := s.fst.force_unique t.fst
  have hd := independent s.fst.value s.snd.value s.rotate.flip.narrow s.narrow.2 s.narrow.1.le
  have fwd : ∀ a ∈ ({g,h} : Set Vec), dot a y' ≤ 1 ∧ dot a z' ≤ 1 := by
    rintro a (rfl|e)
    · exact ⟨s.snd.cross t.snd,s.snd.cross t.trd⟩
    · rw [show a=h from e]
      exact ⟨s.trd.cross t.snd,s.trd.cross t.trd⟩
  have rev : ∀ a ∈ ({g',h'} : Set Vec), dot a y ≤ 1 ∧ dot a z ≤ 1 := by
    rintro a (rfl|e)
    · exact ⟨t.snd.cross s.snd,t.snd.cross s.trd⟩
    · rw [show a=h' from e]
      exact ⟨t.trd.cross s.snd,t.trd.cross s.trd⟩
  rcases s.fork.unique t.fork hd fwd rev with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨s.snd.ray_unique t.snd,s.trd.ray_unique t.trd⟩
  · exact .inr ⟨s.snd.ray_unique t.trd,s.trd.ray_unique t.snd⟩

end SStar
end Oct.Select
