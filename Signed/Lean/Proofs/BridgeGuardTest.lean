import BridgeGuardTree
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Oct.Bridge.Rooted.Guarded
open Oct.Lattice Oct.Motion Oct.Marked Oct.Smooth
open Oct.Lattice.Wind (Along)
open scoped Classical

variable {M J V : Type} [DecidableEq V] [Fintype V]
  {T : Topology M J} {τ : Colour ≃ Colour} {A : Motion.Mesh V} {a : Option M ↪ V}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m : Option M} {u v w : Limb M J}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}
  {d : A.Cycle} {γ : M ⊕ J → ℝ → A.Pt}


def bearing (T : Topology M J) (t : ℝ) (j : J) (u : Limb M J) :=
  (-T.sgn (.inr j)) • ray t (T.colour u.key)

theorem track_ray (b : Track T τ (joint j) u) :
    leaving T (joint j) u.key • ray t (T.colour u.key) = bearing T t j u := by
  rw [b.link.rev.exit];rfl

theorem fan_turns {i k o : Colour} (ik : i ≠ k) (ko : k ≠ o) (oi : o ≠ i)
    (lo : 0 ≤ t) (hi : t ≤ 1) {s : ℝ} (nz : s ≠ 0) :
    Turns (s • ray t i) (s • ray t k) (s • ray t o) ∨
    Turns (s • ray t k) (s • ray t i) (s • ray t o) := by
  have a : 0 < Lattice.det (ray t 0) (ray t 1) := by simp [Lattice.det,ray]
  have b : 0 < Lattice.det (ray t 2) (ray t 0) := by
    rw [Wind.det_rev]
    simp [Lattice.det,ray]
    nlinarith [u_pos,u_lt]
  have c : 0 < Lattice.det (ray t 1) (ray t 2) := by
    rw [show Lattice.det (ray t 1) (ray t 2) = u*(1+q*t) by simp [Lattice.det,ray,q,u];ring]
    exact mul_pos u_pos (by linarith [mul_nonneg q_nn lo])
  have step (r v : XY) (pos : 0 < Lattice.det r v) : 0 < Lattice.det (s • r) (s • v) := by
    rw [show Lattice.det (s • r) (s • v) = s^2 * Lattice.det r v by simp [Lattice.det];ring]
    exact mul_pos (sq_pos_of_ne_zero nz) pos
  have ab := step _ _ a
  have bc := step _ _ c
  have ca := step _ _ b
  fin_cases i <;> fin_cases k <;> fin_cases o <;>
    first | exact (ik rfl).elim | exact (ko rfl).elim | exact (oi rfl).elim
          | exact .inl ⟨ab,bc,ca⟩ | exact .inl ⟨bc,ca,ab⟩ | exact .inl ⟨ca,ab,bc⟩
          | exact .inr ⟨ab,bc,ca⟩ | exact .inr ⟨bc,ca,ab⟩ | exact .inr ⟨ca,ab,bc⟩

variable [Fintype M] [Fintype J]

theorem fork_splay (k : Darts T A p g γ) (emb : Embedded T g γ)
    (b : Glued T τ (.fork e j u v) w) :
    Splay (g (joint j)) (Branch γ u) (Branch γ v) := by
  have nodes := (List.nodup_append.mp b.unique).1.of_cons
  have edges := ((all_join e j u v).nodup_iff.mp
    (List.nodup_append.mp (show ((Limb.fork e j u v).all ++ w.edges).Nodup from
      b.edges.nodup_iff.mpr (Finset.nodup_toList _))).1).of_cons
  apply split_branches k emb b.shift_left.left b.shift_right.left
  · exact List.disjoint_left.mpr fun i a h => (List.nodup_append.mp nodes).2.2 i a i h rfl
  exact List.disjoint_left.mpr fun i a h => (List.nodup_append.mp edges).2.2 i a i h rfl

theorem fan_exit (k : Darts T A p g γ) (emb : Embedded T g γ)
    (h : Fixed T A a p t l g) (live : Live T A p l g) (D : Fits A p d)
    (b : Glued T τ u (.fork e j v w)) (hm : m ∈ u.marks) :
    Nonempty (FanPath d p (g (joint j)) (A.atLabel (a m)) (bearing T t j u) (Branch γ u)) := by
  have good := List.nodup_append.mp b.unique
  have nodup : (joint j :: u.slots).Nodup := by
    exact List.nodup_cons.mpr ⟨fun z => good.2.2 _ z _ (List.mem_cons_self) rfl,good.1⟩
  rw [← track_ray (t:=t) (j:=j) b.left]
  exact exit_path k emb h live D b.left nodup hm

theorem fork_turns (b : Glued T τ (.fork e j u v) w) (lo : 0 ≤ t) (hi : t ≤ 1) :
    Turns (bearing T t j u) (bearing T t j v) (bearing T t j w) ∨
    Turns (bearing T t j v) (bearing T t j u) (bearing T t j w) := by
  have eq : w.key = e := b.same.symm
  cases b.left with
  | fork _ ccw _ _ =>
    obtain ⟨a,b,c⟩ := ccw.distincts
    exact fan_turns c (by rw [eq];exact b.symm) (by rw [eq];exact a) lo hi
      (neg_ne_zero.mpr (T.sgn_ne_zero _))

theorem fork_test (k : Darts T A p g γ) (emb : Embedded T g γ)
    (h : Frozen T A a p t l g) (live : Live T A p l g) (c : A.Cycle)
    (b : Glued T τ (.fork e j u v) w) (hm : m ∈ w.marks)
    {i : V} {δ : ℝ → A.Pt} (edge : A.StraightEdge p (g (joint j)) (A.atLabel i) δ)
    (inside : StrictlyBetween (bearing T t j u)
      (A.coords p (A.atLabel i) - A.coords p (g (joint j))) (bearing T t j v))
    (pq : Splay (g (joint j)) (Branch γ u) (δ '' Set.Icc 0 1))
    (qz : Splay (g (joint j)) (Branch γ v) (δ '' Set.Icc 0 1)) :
    Guard.Test (Arbor.endsAt a) c.r (a m) i := by
  obtain ⟨d,alt,⟨D⟩⟩ := choice c live.pos
  obtain ⟨a₁,p₁⟩ := List.length_pos_iff_exists_mem.mp u.positive
  obtain ⟨a₂,p₂⟩ := List.length_pos_iff_exists_mem.mp v.positive
  obtain ⟨P⟩ := fan_exit k emb h.toFixed live D b.shift_left p₁
  obtain ⟨Q⟩ := fan_exit k emb h.toFixed live D b.shift_right p₂
  obtain ⟨R⟩ := fan_exit k emb h.toFixed live D b.interchange hm
  have tri := fork_turns b h.lo h.hi
  have ne : Lattice.det (bearing T t j u) (bearing T t j v) ≠ 0 := by
    rcases tri with ⟨r,_⟩|⟨r,_⟩
    · exact r.ne'
    rw [Wind.det_rev];exact neg_ne_zero.mpr r.ne'
  obtain ⟨Z⟩ := launch D live.pos edge (S:=δ '' Set.Icc 0 1)
    (fun s hs => ⟨s,hs,rfl⟩) (by
      intro bad
      have r := (inside.det ne).1
      rw [bad] at r
      exact r (by simp [Lattice.det]))
  have end_mem (m : Option M) : a m ∈ Arbor.endsAt a :=
    Finset.mem_image.mpr ⟨m,Finset.mem_univ _,rfl⟩
  have free : Developed.FreePoint (g (joint j)) := fun i => (live.inner j).1 i.val
  exact cross P Q R Z D alt live.pos free (end_mem _) (end_mem _) (end_mem _)
    (fork_splay k emb b) (fork_splay k emb b.shift_left.interchange)
    (fork_splay k emb b.shift_right.interchange) pq qz tri inside

end Oct.Bridge.Rooted.Guarded

