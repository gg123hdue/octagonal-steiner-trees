import MotionSpokeVisible
import MotionPositive

/-! Coherent orientations and exact endpoint cases for the link. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.Smooth
namespace Oct.Motion.Spoke

theorem reverse_area (a b c : XY) : area a c b = - area a b c := by
  unfold area det
  ring

theorem relay {a b c : ℝ} (h : 0 < a*b) (k : 0 < b*c) : 0 < a*c := by
  apply pos_of_mul_pos_left _ (sq_nonneg b)
  convert mul_pos h k using 1
  ring

namespace Order.Panel

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V} {z : V}
    {p : V → XY} {o : Order T z} (F G : o.Panel) {X Y : T.Pt}

def turn (p : V → XY) := area (p z) (p F.a) (p F.b)

theorem lower (hx : X ∈ panel T.faces F.f) (p : V → XY) :
    det (vec p z X) (p F.b - p z) = X.val F.a * F.turn p := by
  change area (p z) (T.coords p X) (p F.b) = _
  have ht : T.Triangle F.f z F.b F.a := F.rev.tri
  rw [reverse_area,T.tri_area p ht hx,reverse_area,mul_neg,neg_neg]
  rfl

theorem higher (hx : X ∈ panel T.faces F.f) (p : V → XY) :
    det (p F.a - p z) (vec p z X) = X.val F.b * F.turn p :=
  T.tri_area p F.tri hx

theorem start_sign (hp : Positive T.faces (Mesh.placement p))
    (hx : X ∈ panel T.faces F.f) (hx' : 0 < X.val F.a) :
    0 < det (vec p z X) (p F.b - p z) * F.turn p := by
  rw [F.lower hx p,mul_assoc,← pow_two]
  exact mul_pos hx' (sq_pos_of_ne_zero (T.area_ne p hp F.tri))

theorem coherent (hp : Positive T.faces (Mesh.placement p)) (e : F.b = G.a) :
    0 < F.turn p * G.turn p := by
  have below := F.lt.trans (e ▸ G.lt : o.r F.b < o.r G.b)
  have diff : F.f ≠ G.f := by
    intro h
    have edge := G.last
    rw [← h,F.tri.eq] at edge
    simp only [Finset.mem_insert, Finset.mem_singleton] at edge
    rcases edge with ez|ea|eb
    · exact G.tri.ik ez.symm
    · exact below.ne (congrArg o.r ea.symm)
    · exact G.tri.jk (e.symm.trans eb.symm)
  have flip : T.Triangle F.f z G.a F.a := e ▸ (show T.Triangle F.f z F.b F.a from F.rev.tri)
  have neg := T.area_sign p hp diff flip G.tri
  rw [reverse_area,← e,neg_mul,neg_lt_zero] at neg
  unfold turn
  rwa [← e]

theorem terminal_ray (hx : X ∈ panel T.faces F.f) (hx' : X.val F.b = 0) :
    T.supported X z F.a := by
  intro k kz ka
  by_cases kb : k = F.b
  · rwa [kb]
  exact hx.2.1 k (by simp [F.tri.eq,kz,ka,kb])

theorem suitable (e : o.r F.b ≤ o.r G.b)
    (hx : X ∈ panel T.faces F.f) (nz : X ≠ T.atLabel z) :
    F.f = G.f ∨ 0 < X.val F.a ∨
    ∃ H : o.Panel, X ∈ panel T.faces H.f ∧ 0 < X.val H.a ∧ o.r H.b ≤ o.r G.b := by
  rcases e.eq_or_lt with eq|lt
  · exact Or.inl (F.same G eq)
  refine Or.inr ?_
  rcases (Mesh.nn X F.a).eq_or_lt with eq|pos
  · right
    obtain ⟨H,ea⟩ := F.next G lt
    have supp : T.supported X z F.b := F.rev.terminal_ray hx eq.symm
    have pos : 0 < X.val F.b := by
      apply lt_of_le_of_ne (Mesh.nn X _)
      intro zero
      exact nz (Mesh.concentrated fun i iz => if b : i = F.b then b.symm ▸ zero.symm
        else supp _ iz b)
    refine ⟨H,Mesh.supported_panel supp H.centre (ea ▸ H.first),by rwa [ea],?_⟩
    exact le_of_not_gt fun bad => lt.not_ge ((G.farther H bad).trans_eq (congrArg o.r ea))
  · exact Or.inl pos

end Order.Panel
end Oct.Motion.Spoke
