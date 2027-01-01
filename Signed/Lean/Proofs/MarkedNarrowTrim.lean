import MarkedNarrow
import MarkedKeep
import MarkedReduceFan

/-! The deletion argument for arbitrary cardinality, using only
the positivity of each pendant edge of the prescribed type. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {A : Tree M J} {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {q : V}
  {T : Mesh V} {m : Option M ↪ V} {n : ℕ}

theorem narrow_trim (D : Complex V) {a b : V} (g : Polygon D) (pos : Positive D (dev p))
    (r : Ray D (dev p) q a b) (rim : Rim D {q,a}) (many : 2 ≤ Fintype.card M)
    (tips : Tips A l) (lt : (vertices (trim D q)).card < n) :
    Narrow A (trim D q) p s l n := by
  obtain ⟨L,R,k⟩ := g.fork r.face rim
  obtain ⟨qa,qb,ab⟩ := turn_ne (dev p) r.area
  rw [k.trim_eq qa qb] at lt ⊢
  have t := k.right.piece (by simp [ab]) k.sub.2 (pos.valid g)
  obtain ⟨h1,h2⟩ := k.right.both
  have solid := h1.solid h2 t.solid
  have top := (covers_sub (subset_union_right :
    insert {a,b} R ⊆ trim L q ∪ insert {a,b} R)).vert
  have base : Narrow A (insert {a,b} R) p s l n :=
    Narrow.cover (t.narrow many tips ((card_le_card (h1.vert.trans top)).trans_lt lt))
      t.solid h1 h2
  by_cases m : L=∅
  · rw [m,show trim (∅ : Complex V) q = ∅ by simp [trim],empty_union]
    exact base
  obtain ⟨gl,pl,rim',c,u⟩ := k.tail g r pos m
  have lower := (trim_cases L gl pl u rim' (f:=id) (m:=0) alpha_pos.le).1
  have left := (covers_sub (subset_union_left :
    trim L q ⊆ trim L q ∪ insert {a,b} R)).vert
  exact (k.trim_seam (dev p) qb m).narrow many tips
    (Tested.safe (tested_trim gl pl u rim') lower)
    (Tested.safe (Tested.cover t.tested t.solid h1 h2) solid)
    (narrow_trim L gl pl u rim' many tips ((card_le_card left).trans_lt lt)) base
termination_by (vertices D).card
decreasing_by exact k.smaller_left ab

theorem Earned.narrow_fan [Finite V] (d : Earned A T.faces (T.idx ∘ m) p s l)
    (many : 2 ≤ Fintype.card M) (tips : Tips A l)
    (pos : Positive T.faces (dev p)) (sector : Sector (vertices T.faces) (dev p) q)
    (free : ∀ i, m i ≠ q) : SmallerType A T.faces (T.idx ∘ m) p s l (vertices T.faces).card := by
  obtain ⟨B,w,hp,straight⟩ := thread_straighten T.polygon pos sector
  have full (i) : i ∈ vertices B := by rw [←w.same.boundary.same];exact T.full i
  let U : Mesh V := ⟨B,w.same.disk,full⟩
  have e : Earned A U.faces (U.idx ∘ m) p s l := w.earned d
  have u : SmallerType A U.faces (U.idx ∘ m) p s l (vertices T.faces).card := by
    rw [w.same.boundary.same] at sector
    obtain ⟨a,b,r,rim⟩ := sector.start w.same.disk hp (full q)
    obtain ⟨z,k,chain⟩ := fan_of_rim B w.same.disk hp r rim straight
    obtain ⟨f,g⟩ := e.witness
    have fixed : Fixed A U m p s l f := Carried.to_fixed g
    obtain ⟨u,h,_⟩ := fan_carry chain sector fixed hp e.lo e.hi e.nonneg free
    have solid := (trim_cases (f:=id) (m:=0) B w.same.disk hp r rim alpha_pos.le).1
    have rem : Earned A (trim B q) (keepMark U m free) p s l :=
      (trim_cover B q).earned (w.same.disk.solid (dev p)) solid (fun _ => rfl) e ⟨u,h⟩
    have red := narrow_trim B w.same.disk hp r rim many tips
      (n:=(vertices T.faces).card) (by rw [trim_vertices,w.same.boundary.same]; exact card_erase_lt_of_mem (full q)) _ rem
    exact red.back (Passage.cover (trim_cover B q) solid (fun _ => rfl))
  exact u.back (Passage.thread w _)

end Oct.Marked
