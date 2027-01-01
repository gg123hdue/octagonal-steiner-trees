import BridgeGuardLift
/-! The crosscut obstruction is a guarded pair, uniformly separated up to completion. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice Oct.Motion Oct.Marked Oct.Smooth
open Oct.Extremal (plain)
open Oct.Arbor (anchors endsAt)
open Filter _root_.Topology
open scoped Classical

variable {M J V : Type} [DecidableEq V] [Fintype V]
  {T : Topology M J} {τ : Colour ≃ Colour} {A : Motion.Mesh V} {a : Option M ↪ V}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m : Option M} {u v w : Limb M J}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}
  {d : A.Cycle} {γ : M ⊕ J → ℝ → A.Pt}


variable [Fintype M] [Fintype J] {s : FixedState M J A} {b : ℝ}

theorem Guarded.patch_limit (h : s ∈ completion T A a)
    (pos : 0 < b) (left : b < s.2.1.1 u.key) (right : b < s.2.1.1 v.key)
    (near : ∀ᶠ y in 𝓝 s, y ∈ diagrams T A a →
      ∃ P : SectorPatch T A y.1 y.2.1.2 y.2.1.1 y.2.2 j u v, P.eps = b) :
    ∃ P : SectorPatch T A s.1 s.2.1.2 s.2.1.1 s.2.2 j u v, P.eps = b := by
  have := completion_approach h
  let L := Ultrafilter.of (𝓝[diagrams T A a] s)
  have sub : (L : Filter (FixedState M J A)) ≤ 𝓝[diagrams T A a] s := Ultrafilter.of_le _
  have ht : Tendsto id (L : Filter (FixedState M J A)) (𝓝 s) :=
    tendsto_id.mono_left (sub.trans nhdsWithin_le_nhds)
  have pick (y : FixedState M J A) :
      ∃ X Y : A.Pt, (∃ P : SectorPatch T A y.1 y.2.1.2 y.2.1.1 y.2.2 j u v, P.eps = b) →
        ∃ P : SectorPatch T A y.1 y.2.1.2 y.2.1.1 y.2.2 j u v, P.eps = b ∧ P.x = X ∧ P.y = Y := by
    by_cases ok : ∃ P : SectorPatch T A y.1 y.2.1.2 y.2.1.1 y.2.2 j u v, P.eps = b
    · obtain ⟨P,e⟩ := ok
      exact ⟨P.x,P.y,fun _ => ⟨P,e,rfl,rfl⟩⟩
    exact ⟨s.2.2 (joint j),s.2.2 (joint j),fun e => (ok e).elim⟩
  choose X Y hs using pick
  obtain ⟨x,_,hx⟩ := compact_pick (a:=X) (l:=L) isCompact_univ
    (Eventually.of_forall (fun _ => Set.mem_univ _))
  obtain ⟨y,_,hy⟩ := compact_pick (a:=Y) (l:=L) isCompact_univ
    (Eventually.of_forall (fun _ => Set.mem_univ _))
  have good : ∀ᶠ i in (L : Filter (FixedState M J A)),
      ∃ P : SectorPatch T A i.1 i.2.1.2 i.2.1.1 i.2.2 j u v, P.eps = b ∧ P.x = X i ∧ P.y = Y i := by
    filter_upwards [ht.eventually near, (show ∀ᶠ i in (L : Filter (FixedState M J A)),
      i ∈ diagrams T A a from sub self_mem_nhdsWithin)] with i q mem
    exact hs i (q mem)
  have hp := ht.fst_nhds
  have atNode (x : Node M J) := tendsto_pi_nhds.mp ht.snd_nhds.snd_nhds x
  have cp := A.coords_limit hp (atNode (joint j))
  have cx := A.coords_limit hp hx
  have cy := A.coords_limit hp hy
  have direction (z : Limb M J) := (tendsto_const_nhds (x:=b)).smul
    ((tendsto_const_nhds (x:=-T.sgn (.inr j))).smul (((Motion.ray_cont (T.colour z.key)).tendsto s.2.1.2).comp
      ht.snd_nhds.fst_nhds.snd_nhds))
  refine ⟨⟨b,x,y,pos,left,right,?_,?_,?_,?_,?_⟩,rfl⟩
  · apply tendsto_nhds_unique _ (direction u)
    apply (cx.sub cp).congr'
    filter_upwards [good] with i hi
    obtain ⟨P,ep,hx,hy⟩ := hi
    simpa only [Function.comp_apply,id_eq,hx,ep] using P.px
  · apply tendsto_nhds_unique _ (direction v)
    apply (cy.sub cp).congr'
    filter_upwards [good] with i hi
    obtain ⟨P,ep,hx,hy⟩ := hi
    simpa only [Function.comp_apply,id_eq,hy,ep] using P.py
  · apply tendsto_nhds_unique _ (fixed_rho_limit 0 hp (atNode (joint j)) (atNode u.root))
    apply ((fixed_rho_limit 0 hp (atNode (joint j)) hx).add (fixed_rho_limit 0 hp hx (atNode u.root))).congr'
    filter_upwards [good] with i hi
    obtain ⟨P,_,hx,_⟩ := hi
    rw [← hx]
    exact P.ax
  · apply tendsto_nhds_unique _ (fixed_rho_limit 0 hp (atNode (joint j)) (atNode v.root))
    apply ((fixed_rho_limit 0 hp (atNode (joint j)) hy).add (fixed_rho_limit 0 hp hy (atNode v.root))).congr'
    filter_upwards [good] with i hi
    obtain ⟨P,_,_,hy⟩ := hi
    rw [← hy]
    exact P.ay
  apply tendsto_nhds_unique _ (((Motion.G_cont 0).tendsto _).comp (cx.sub cy))
  apply (fixed_rho_limit 0 hp hx hy).congr'
  filter_upwards [good] with i hi
  obtain ⟨P,_,hx,hy⟩ := hi
  simpa only [Function.comp_apply,id_eq,hx,hy] using P.chord

theorem Pivot.sector (h : s ∈ completion T A a)
    (level : 1 ≤ alpha * plain A.faces (anchors A a) s.1)
    (k : Pivot T τ (touches A s.1 s.2.2 m) m e j u v w)
    (c : A.Cycle) (_side : A.ExactSides c)
    (guard : ∀ i z, Guard.Test (endsAt a) c.r i z → 0 < MST.bottle (Motion.Tilt.base A s.1) i z)
    {r : ℝ} (hr : 0 < r) :
    ∃ P : SectorPatch T A s.1 s.2.1.2 s.2.1.1 s.2.2 j u v, P.eps < r := by
  have state := completion_states h
  have left := state.cut_head k.glued.shift_left.left k.centre k.left
  have right := state.cut_head k.glued.shift_right.left k.centre k.right
  have gap (i : V) (test : Guard.Test (endsAt a) c.r (a m) i) :
      0 < A.oct s.1 (s.2.2 (joint j)) (A.atLabel i) := by
    have low := (guard _ _ test).trans_le (MST.bottle_edge
      (show 0 ≤ Motion.Tilt.base A s.1 (a m) i from (A.polygon.joined _ _ _).nonneg))
    unfold Motion.Tilt.base at low
    have tri := A.oct_triangle s.1 (s.2.2 (leaf m)) (s.2.2 (joint j)) (A.atLabel i)
    have touch : A.oct s.1 (s.2.2 (joint j)) (s.2.2 (leaf m)) = 0 := k.centre
    rw [A.oct_symm s.1 (s.2.2 (leaf m)) (s.2.2 (joint j)),touch,state.placed,zero_add] at tri
    exact low.trans_le tri
  have gap_small : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ i, Guard.Test (endsAt a) c.r (a m) i →
      b < A.oct s.1 (s.2.2 (joint j)) (A.atLabel i) := by
    apply eventually_all.mpr
    intro i
    by_cases test : Guard.Test (endsAt a) c.r (a m) i
    · exact ((eventually_lt_nhds (gap i test)).filter_mono nhdsWithin_le_nhds).mono
        (fun _ q _ => q)
    exact Eventually.of_forall (fun _ h => (test h).elim)
  obtain ⟨b,⟨small,ok⟩,hb⟩ := ((gap_small.and
    ((eventually_lt_nhds (lt_min hr (lt_min left right))).filter_mono nhdsWithin_le_nhds)).and
      self_mem_nhdsWithin).exists
  have pos : 0 < b := hb
  obtain ⟨br,bl,bv⟩ := (lt_min_iff.mp ok).imp_right lt_min_iff.mp
  have nearby : ∀ᶠ y in 𝓝 s, ∀ i, Guard.Test (endsAt a) c.r (a m) i →
      b < A.oct y.1 (y.2.2 (joint j)) (A.atLabel i) := by
    apply eventually_all.mpr
    intro i
    by_cases test : Guard.Test (endsAt a) c.r (a m) i
    · have limit : Tendsto (fun y : FixedState M J A =>
          A.oct y.1 (y.2.2 (joint j)) (A.atLabel i)) (𝓝 s)
          (𝓝 (A.oct s.1 (s.2.2 (joint j)) (A.atLabel i))) :=
        A.oct_limit continuous_fst.continuousAt (fixed_oct_sites tendsto_id _) tendsto_const_nhds
      exact (limit.eventually (lt_mem_nhds (small i test))).mono fun _ q _ => q
    exact Eventually.of_forall (fun _ h => (test h).elim)
  have len (e : M ⊕ J) : Continuous (fun y : FixedState M J A => y.2.1.1 e) := by fun_prop
  obtain ⟨P,eq⟩ := Guarded.patch_limit (j:=j) (u:=u) (v:=v) h pos bl bv (by
    filter_upwards [k.stays state level bl bv,nearby,((len u.key).tendsto s).eventually (lt_mem_nhds bl),
      ((len v.key).tendsto s).eventually (lt_mem_nhds bv)] with y ball labels l r regular
    exact Guarded.real_patch y regular c k.glued k.outside pos l r (ball regular.1) labels)
  exact ⟨P,eq.trans_lt br⟩

end Oct.Bridge.Rooted

