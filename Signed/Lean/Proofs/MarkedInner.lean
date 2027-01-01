import MarkedWall
import MarkedChord

/-!
Every Steiner junction is in the abstract interior. At an exposed
side, all outgoing displacements satisfy the same weak half-plane
inequality, contradicting the strict local two-arm tests.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Pressure Filter
open scoped Topology Classical
variable {V : Type} [DecidableEq V] {T : Mesh V} {p : V → XY}
  {n : ℕ} {hp : Positive T.faces (Mesh.placement p)} {K : List (T.Pt × T.Pt)}
  {s : Finset V} {i j : V} {u : XY} {m x : T.Pt}

theorem Wall.nonpos (w : Wall T p i j u) (hx : m.val ∈ simplex {i,j})
    (free : ∀ k, m ≠ T.atLabel k) (st : (T.surface n p hp).Straight m x)
    (pos : 0 < T.rho n p m x) : dot u (armVec (T.surface n p hp) m x) ≤ 0 := by
  let S := T.surface n p hp
  have near : ∀ᶠ z in 𝓝 m, dot u (T.coords p z) ≤ dot u (p i) :=
    (w.near m hx free).mono fun _ e => e.1
  obtain ⟨r,hr,b⟩ := near_in_radius S (P:=fun z => dot u (T.coords p z) ≤ dot u (p i)) near
  obtain ⟨t,lo,hi,small,_⟩ := Surface.small_scale (a:=S.d m x) (b:=0) hr
  obtain ⟨z,h,k⟩ := S.split m x t lo hi
  have c := S.subpoint st pos lo hi h k
  have l : dot u (S.p z) ≤ dot u (S.p m) := (b z (h.trans_lt small)).trans_eq (w.full m hx).symm
  have q := sub_nonpos.mpr l
  rw [← dot_sub',c,dot_smul'] at q
  exact nonpos_of_mul_nonpos_right q lo

theorem SmoothNet.inner [Finite V] (h : SmoothNet (T.surface n p hp) s K)
    (k : m ∈ nodes K) (out : m ∉ s.image T.atLabel) : T.Interior m := by
  obtain ⟨x,y,z,a,b,c,xy,xz,yz⟩ := two_lt_card_iff.mp (h.opt.branch k out)
  have free : ∀ i, m ≠ T.atLabel i := h.unmarked a out
  refine ⟨free,?_⟩
  intro i j ne side hx
  obtain ⟨u,w⟩ := side_wall hp ne side
  have normal := (h.angles out a b c xy xz yz).no_half
    (w.nonpos hx free (h.straight a) (h.positive a))
    (w.nonpos hx free (h.straight b) (h.positive b))
    (w.nonpos hx free (h.straight c) (h.positive c))
  exact w.ne normal

end Oct.Marked
