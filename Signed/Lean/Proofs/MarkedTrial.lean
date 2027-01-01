import MarkedTips

/-!
A free junction can move a short way toward each adjacent endpoint.
Testing these three directions suffices for force balance because the
outgoing displacement vectors span the plane as a positive cone.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Smooth Oct.Pressure Filter
open scoped Topology
variable {X I : Type} [TopologicalSpace X] {n : ℕ} {S : Surface X I n}
  {m x y z u v w : X} {r t : ℝ}

theorem toward_arm (h : LocalFlat S m r) (a : Tip S m x t r u)
    (b : Tip S m y t r v) (c : Tip S m z t r w) (ht : 0 < t)
    (test : ∀ l, S.d m x + S.d m y + S.d m z ≤ S.d l x + S.d l y + S.d l z) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      let X := armVec S m x
      let Y := armVec S m y
      let Z := armVec S m z
      G n X + G n Y + G n Z ≤ G n (X-δ • X) + G n (Y-δ • X) + G n (Z-δ • X) := by
  have near : ∀ᶠ δ in 𝓝 (0:ℝ), δ < 1 := gt_mem_nhds zero_lt_one
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with δ hd low
  obtain ⟨l,hl,k⟩ := h.along (z:=u) (by linarith [a.near,h.1]) (show 0 < δ from low) hd
  rw [a.along,smul_comm δ t] at k
  dsimp only
  apply le_of_mul_le_mul_left _ ht
  linarith only [h.reduce a ht hl k,h.reduce b ht hl k,h.reduce c ht hl k,test l]

theorem toward_derivative {x y z : XY} (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (h : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      G n x + G n y + G n z ≤ G n (x-δ • x) + G n (y-δ • x) + G n (z-δ • x)) :
    dot (Select.grad n x + Select.grad n y + Select.grad n z) x ≤ 0 := by
  have hb := ((Select.away n hx x).add (Select.away n hy x)).add (Select.away n hz x)
  have k : 0 ≤ -dot (Select.grad n x) x + -dot (Select.grad n y) x +
      -dot (Select.grad n z) x := by
    apply Select.right_le (Select.line (G n x+G n y+G n z) 0) hb (by simp)
    simpa using h
  rw [dot_add,dot_add]
  linarith

theorem local_balance (h : LocalFlat S m r) (a : Tip S m x t r u)
    (b : Tip S m y t r v) (c : Tip S m z t r w) (ht : 0 < t)
    (test : ∀ l, S.d m x + S.d m y + S.d m z ≤ S.d l x + S.d l y + S.d l z)
    (nx : armVec S m x ≠ 0) (ny : armVec S m y ≠ 0) (nz : armVec S m z ≠ 0)
    (tri : Select.Triple (armVec S m x) (armVec S m y) (armVec S m z)
      (Select.grad n (armVec S m x)) (Select.grad n (armVec S m y))
      (Select.grad n (armVec S m z))) :
    Select.grad n (armVec S m x) + Select.grad n (armVec S m y) +
      Select.grad n (armVec S m z) = 0 := by
  apply tri.no_half
  · exact toward_derivative nx ny nz (toward_arm h a b c ht test)
  · rw [add_comm (Select.grad n (armVec S m x)) _]
    exact toward_derivative ny nx nz (toward_arm h b a c ht (fun l => by linarith only [test l]))
  · rw [add_comm (_+_) _,← add_assoc]
    exact toward_derivative nz nx ny (toward_arm h c a b ht (fun l => by linarith only [test l]))

end Oct.Marked
