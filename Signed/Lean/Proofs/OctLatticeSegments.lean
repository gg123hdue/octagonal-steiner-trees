import OctLatticeTurns

/-!
Termwise domination in a cyclic list of gaps whose tree turns are all at most eight.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Bridge

variable {t : ℝ} {k a d : ℕ} {G : Geometry r t k} {xs u : List ℕ}

/-- All turns are compared to the corresponding occupied fan counts. -/
theorem Track.compare (track : Track a d xs u) {i : ℕ} (lo : 1 ≤ i)
    (hi : i+u.length ≤ G.M.m) (heads : xs = run G.dir i xs.length)
    (short : ∀ v ∈ u, v ≤ 8) :
    a = G.dir i ∧ d = G.dir (i+u.length) ∧
      u.sum ≤ (run G.angle i u.length).sum ∧
      ((run G.angle i u.length).sum ≤ u.sum → u = run G.angle i u.length) := by
  induction track generalizing i with
  | one h =>
    have e : h = G.dir i := (List.cons.inj heads).1
    simp [e]
  | @join a b c d v xs ys u w l r hr il ir =>
    rw [List.length_append,List.length_cons] at hi
    rw [List.length_append] at heads
    obtain ⟨hx,hy⟩ := split_run heads rfl
    obtain ⟨ia,ib,lb,le⟩ := il lo (by omega) hx
      (fun j hj => short j (List.mem_append_left _ hj))
    have ix := l.size
    obtain ⟨ic,id,rb,re⟩ := ir (i:=i+xs.length) (by omega) (by omega) hy
      (fun j hj => short j (by simp [hj]))
    have hv := short v (by simp)
    rw [show i+xs.length=i+u.length+1 by omega] at ic
    rw [ib,ic] at hr
    have ge := gap_residue (G:=G) (i:=i+u.length) (by omega) (by omega)
    have gv := hr.le ge (by unfold Geometry.angle; omega) hv
    refine ⟨ia,?_,?_⟩
    · rw [List.length_append,List.length_cons,show i+(u.length+(w.length+1)) =
        i+xs.length+w.length by omega]
      exact id
    · rw [List.length_append,List.length_cons,run_split,run_next,
        show i+u.length+1 = i+xs.length by omega]
      simp only [List.sum_append,List.sum_cons]
      constructor
      · omega
      intro he
      have hl := le (by omega)
      have hu := re (by omega)
      rw [hl,hu,show v = G.angle (i+u.length) by omega]
      simp only [run_length]

theorem fan_telescope (G : Geometry r t k) (i n : ℕ)
    (lo : 1 ≤ i) (hi : i+n ≤ G.M.m+1) :
    (run G.angle i n).sum + G.back i = (run G.fan i n).sum + G.back (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have step := ih (i+1) (by omega) (by omega)
    have inside : G.front i < G.fan i := G.inside i lo (by omega)
    have total : G.fan i = 1 + G.front i + G.back i := by unfold Geometry.back; omega
    rw [run_next,run_next,List.sum_cons,List.sum_cons,Geometry.angle,
      show i+n.succ = i+1+n by omega]
    omega

theorem total_gaps (G : Geometry r t k) (hm : 1 ≤ G.M.m) :
    (run G.angle 1 (G.M.m-1)).sum + lastGap G = (run G.fan 1 G.M.m).sum := by
  have eq := fan_telescope G 1 (G.M.m-1) le_rfl (by omega)
  rw [show 1+(G.M.m-1)=G.M.m by omega] at eq
  have inside : G.front G.M.m < G.fan G.M.m := G.inside _ hm le_rfl
  have total : G.fan G.M.m = 1+G.front G.M.m+G.back G.M.m := by
    unfold Geometry.back; omega
  have hs := run_split G.fan 1 (G.M.m-1) 1
  rw [Nat.sub_add_cancel hm,show 1+(G.M.m-1)=G.M.m by omega] at hs
  rw [hs,List.sum_append,show run G.fan G.M.m 1 = [G.fan G.M.m] from rfl]
  simp only [lastGap,List.sum_cons,List.sum_nil]
  omega

variable {s : ℝ} {f : Frame r s k} {x y : Bridge.Tree ℝ}

theorem read_short (hl : x.Pure f true) (hu : y.Pure f false) (hc : x.col=y.col)
    (sites : x.labels++y.labels = run G.M.label 1 G.M.m)
    (rays : x.heads true++y.heads false = run G.dir 1 G.M.m)
    (short : (∀ t ∈ ledger x y, t ≤ 8) ∧ closing x y ≤ 8)
    (budget : (run G.fan 1 G.M.m).sum ≤ 4*(G.M.m-2)) : Read G x y := by
  have hs := congrArg List.length sites
  rw [List.length_append,run_length] at hs
  change x.count+y.count=G.M.m at hs
  have hm : 1 ≤ G.M.m := by have := x.count_pos; omega
  have hn := congrArg List.length rays
  rw [run_length] at hn
  obtain ⟨i,j,track,hend⟩ := cyclic_track hl hu hc
  have he := track.size
  have hh : 1+(ledger x y).length = G.M.m := by omega
  obtain ⟨hi,hj,_,cmp⟩ := track.compare (G:=G) (i:=1) le_rfl hh.le
    (by rw [hn]; exact rays) short.1
  rw [hh] at hj
  rw [hi,hj] at hend
  have last := hend.le (last_residue hm) (by unfold lastGap; omega) short.2
  have tg := total_gaps G hm
  have tt := total_turns hl hu
  have hw : (ledger x y).length = G.M.m-1 := by omega
  have ht := cmp (by rw [hw]; omega)
  rw [hw,← hs] at ht
  rw [← hs] at sites rays
  exact ⟨hs.symm,sites,rays,ht⟩

end
end Oct.Lattice
