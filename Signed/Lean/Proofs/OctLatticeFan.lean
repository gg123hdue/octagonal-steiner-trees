import OctLatticeCompass
import BridgeGeometry

/-!
A specified triangle occurrence in a lifted fan supplies the checker offset.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Bridge
open Disk (sect)

variable {M : Mesh r} {i x a b d k : ℕ} {pre post tail : List ℕ}

theorem sect_lt (k i : ℕ) : sect k i < 8 := by unfold sect; omega

/-- Along a listed fan count the full increments, keeping their winding
number while computing the two end directions modulo eight. -/
theorem fan_prefix (k : ℕ) (full : M.star i = x::tail)
    (hit : x::tail = pre ++ a::post) (n : ℕ) :
    (sect k (M.code i x) + sweep (M.code i x) pre.length)%8 = sect k (M.code i a) ∧
    sweep (M.code i x) (pre.length+n) =
      sweep (M.code i x) pre.length + sweep (M.code i a) n := by
  have aux (lhs : List ℕ) (hn : M.star i = lhs ++ x::tail) :
      (sect k (M.code i x) + sweep (M.code i x) pre.length)%8 = sect k (M.code i a) ∧
      sweep (M.code i x) (pre.length+n) =
        sweep (M.code i x) pre.length + sweep (M.code i a) n := by
    clear full
    induction pre generalizing lhs x tail with
    | nil =>
      have e := (List.cons.inj hit).1
      rw [e,List.length_nil,sweep,Nat.add_zero,Nat.mod_eq_of_lt (sect_lt _ _),
        Nat.zero_add,Nat.zero_add]
      exact ⟨rfl,rfl⟩
    | cons y pre ih =>
      simp only [List.cons_append,List.cons.injEq] at hit
      obtain ⟨hx,ht⟩ := hit
      subst y
      subst tail
      obtain ⟨v,t,eh⟩ : ∃ v t, pre ++ a::post = v::t := by
        cases pre <;> exact ⟨_,_,rfl⟩
      rw [eh] at hn
      have hs := M.nextRay (i:=i) (a:=x) (b:=v) ⟨lhs,t,hn⟩
      have hn' : M.star i = (lhs ++ [x]) ++ v::t := by rw [hn]; simp
      have hu := (stepCount k _ (M.range i x)).2
      obtain ⟨hr,hz⟩ := ih eh.symm (lhs++[x]) hn'
      rw [← hs] at hu
      rw [List.length_cons,Nat.succ_add,sweep,sweep,← hs]
      exact ⟨by omega,by omega⟩
  exact aux [] full

/-- The value depends on the occurrence of the triangle. Two copies of
the same compass direction in one fan can have different offsets. -/
def offset (M : Mesh r) (i k x a d n : ℕ) : ℕ :=
  sweep (M.code i x) n + (d+8-sect k (M.code i a))%8 - 1

theorem lifted_ray {p : ℕ → ℝ × ℝ} {w : ℝ × ℝ} {l : ℝ}
    (full : M.star i = x::tail)
    (hit : M.star i = pre ++ a::b::post)
    (cell : Between (p a-p i) w (p b-p i))
    (hd : d < 8) (hl : 0 < l) (ray : w = l • compass d)
    (angles : ∀ j ∈ M.star i, InSector (sect k (M.code i j)) (p j-p i)) :
    let f := offset M i k x a d pre.length
    (f + sect k (M.code i x) + 1)%8 = d ∧
    f < sweep (M.code i x) tail.length ∧
    sweep (M.code i x) pre.length ≤ f ∧
    f < sweep (M.code i x) pre.length + width (M.code i a) := by
  have hh : successive (M.star i) a b := ⟨pre,post,hit⟩
  have hs := (stepCount k _ (M.range i a)).2
  rw [← M.nextRay hh] at hs
  have ha := angles a (by rw [hit]; simp)
  have hb := angles b (by rw [hit]; simp)
  have hw : width (M.code i a) ≤ 2 := by unfold width; split <;> omega
  rw [ray] at cell
  have h := (cone_iff (sect_lt _ _) (sect_lt _ _) hd ha hb hw hs).mp (cell.unscale hl)
  obtain ⟨hr,hz⟩ := fan_prefix k full (full.symm.trans hit) (post.length+1)
  have hlen := congrArg List.length (full.symm.trans hit)
  simp only [List.length_cons,List.length_append] at hlen
  rw [show tail.length = pre.length + (post.length+1) by omega]
  rw [show sweep (M.code i a) (post.length+1) = width (M.code i a) +
    sweep ((M.code i a+1)%6) post.length by rfl] at hz
  dsimp only [offset]
  have hu := sect_lt k (M.code i a)
  omega

end
end Oct.Lattice
