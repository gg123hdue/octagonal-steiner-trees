import OctLatticeSweep

/-!
Exact endpoints of a fan split by an actual compass arm.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Bridge
open Disk (sect)

/-- The two partial sums refer to the specified occurrence of a face.
Each is expressed as a sequence of actual Euclidean angles, with one
partial angle in the marked face. -/
def Occupied (v : ℕ → ℝ × ℝ) (x y a b : ℕ) (pre post : List ℕ)
    (w : ℝ × ℝ) (A B : ℝ) : Prop :=
  ∃ (left right : List ℕ) (s t u z : ℝ),
    pre ++ [a] = x::left ∧ b::post = right++[y] ∧
    Swept v x left a s ∧ Corner (v a) w t ∧ Corner w (v b) u ∧ Swept v b post y z ∧
    A = s+t ∧ B = u+z

variable {M : Mesh r} {v : ℕ → ℝ × ℝ} {k i a b x y d : ℕ}
    {pre post middle : List ℕ} {w : ℝ × ℝ}

private theorem peel {l r t : List ℕ} (hne : l ≠ []) (h : x::t = l++r) :
    ∃ q, l = x::q := by
  cases l with
  | nil => contradiction
  | cons a q =>
    have e := (List.cons.inj h).1
    exact ⟨q,by rw [e]⟩

private theorem ends (h : x::(middle++[y]) = pre++a::b::post) :
    (∃ l, pre++[a] = x::l) ∧ (∃ q, b::post = q++[y]) := by
  constructor
  · exact peel (r:=b::post) (t:=middle++[y]) (by simp) (by rw [h]; simp)
  · have e : y :: (middle.reverse++[x]) = (b::post).reverse ++ (pre++[a]).reverse := by
      simpa using congrArg List.reverse h
    obtain ⟨q,hq⟩ := peel (by simp) e
    exact ⟨q.reverse,by simpa using congrArg List.reverse hq⟩

theorem FanSectors.occupy (g : FanSectors M k i v)
    (full : M.star i = x::(middle++[y])) (hit : M.star i = pre++a::b::post)
    (cell : Between (v a) w (v b)) (hd : d<8) {l : ℝ} (hl : 0<l) (ray : w=l • compass d) :
    let F := offset M i k x a d pre.length
    let B := sweep (M.code i x) (middle.length+1) - F - 1
    Occupied v x y a b pre post w ((F:ℝ)+1-eps M k i v x) ((B:ℝ)+eps M k i v y) := by
  have both := full.symm.trans hit
  obtain ⟨⟨left,el⟩,⟨right,er⟩⟩ := ends both
  have hlft := g.swept (p:=[]) (q:=b::post) (by rw [← el,hit]; simp) el.symm
  have hrt := g.swept (p:=pre++[a]) (q:=[]) (by rw [hit]; simp) er
  have eqn := congrArg List.length el
  simp only [List.length_append,List.length_cons,List.length_nil] at eqn
  rw [show left.length = pre.length by omega] at hlft
  have adj : successive (M.star i) a b := ⟨pre,post,hit⟩
  have ha := g a (by rw [hit]; simp)
  have hb := g b (by rw [hit]; simp)
  obtain ⟨h1,h2,tu,tv⟩ := split_corner ha hb (sect_lt _ _) (sect_lt _ _) hd
    (width_bound _).2 (next_sector adj k) hl ray cell
  have hz := (fan_prefix k full both (post.length+1)).2
  rw [show sweep (M.code i a) (post.length+1) = width (M.code i a) +
    sweep ((M.code i a+1)%6) post.length by rfl,← M.nextRay adj] at hz
  have hm := congrArg List.length both
  simp only [List.length_cons,List.length_append,List.length_nil] at hm
  rw [show pre.length+(post.length+1) = middle.length+1 by omega] at hz
  let n := (d+8-sect k (M.code i a))%8
  let F := offset M i k x a d pre.length
  let B := sweep (M.code i x) (middle.length+1) - F - 1
  have hf : F+1 = sweep (M.code i x) pre.length + n := by unfold F offset n; omega
  have hb' : B+n = width (M.code i a) + sweep (M.code i b) post.length := by
    unfold B n
    unfold n at hf
    omega
  have hfr : (F:ℝ)+1 = (sweep (M.code i x) pre.length:ℝ) + n := by exact_mod_cast hf
  have hbr : (B:ℝ)+n = (width (M.code i a):ℝ) + sweep (M.code i b) post.length := by
    exact_mod_cast hb'
  refine ⟨left,right,_,_,_,_,el,er,hlft,tu,tv,hrt,?_,?_⟩
  · unfold eps
    linarith only [hfr]
  · unfold eps
    linarith only [hbr]

end
end Oct.Lattice
