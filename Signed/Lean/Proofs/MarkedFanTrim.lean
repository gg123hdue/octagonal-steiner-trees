import MarkedReduceFan

/-! The equality version of fan deletion. Use a positive triangulation
whose spokes turn weakly to the right, delete the unused fan, then
keep the unique component carrying the unit price. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Smooth Oct.Margin
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {A : Tree M J} {p : V → XY} {q : V} {t : ℝ} {l : M ⊕ J → ℝ}
  {T : Mesh V} {m : Option M ↪ V}

theorem Earned.delete_fan [Finite V] (d : Earned A T.faces (T.idx ∘ m) p t l)
    (many : 2 ≤ Fintype.card M) (gap : Gap (Fintype.card M))
    (pos : Positive T.faces (dev p)) (sector : Sector (vertices T.faces) (dev p) q)
    (free : ∀ i, m i ≠ q) : Reduced A T.faces (T.idx ∘ m) p t l := by
  obtain ⟨B,w,hp,straight⟩ := thread_straighten T.polygon pos sector
  have full (i) : i ∈ vertices B := by rw [←w.same.boundary.same];exact T.full i
  let U : Mesh V := ⟨B,w.same.disk,full⟩
  have e : Earned A U.faces (U.idx ∘ m) p t l := w.earned d
  have u : Reduced A U.faces (U.idx ∘ m) p t l := by
    rw [w.same.boundary.same] at sector
    obtain ⟨a,b,r,rim⟩ := sector.start w.same.disk hp (full q)
    obtain ⟨z,k,chain⟩ := fan_of_rim B w.same.disk hp r rim straight
    obtain ⟨f,g⟩ := e.witness
    have fixed : Fixed A U m p t l f := Carried.to_fixed g
    obtain ⟨u,h,_⟩ := fan_carry chain sector fixed hp e.lo e.hi e.nonneg free
    have solid := (trim_cases (f:=id) (m:=0) B w.same.disk hp r rim alpha_pos.le).1
    have rem : Earned A (trim B q) (keepMark U m free) p t l :=
      (trim_cover B q).earned (w.same.disk.solid (dev p)) solid (fun _ => rfl) e ⟨u,h⟩
    have red := ready_trim B w.same.disk hp r rim many gap _ rem
    exact red.reduce (by rw [trim_vertices];exact card_erase_lt_of_mem (full q))
      (Tracks.cover (trim_cover B q) solid (fun _ => rfl))
  exact u.back (by rw [w.same.boundary.same]) (Tracks.thread w _)

end Oct.Marked
