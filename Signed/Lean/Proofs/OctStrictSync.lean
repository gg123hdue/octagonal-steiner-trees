import OctStrictMix
import OctDirectSync

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Direct.Tie
open Oct.Lattice 
open scoped Classical
local notation "V" => (ℝ × ℝ)
variable {X Y F : Fin 3 → V} {i j : Fin 3} {H : V → ℝ}

theorem common_exchange (cost : StrictCost H) (bal : PolarTriple F)
    (first : ∀ k, Select.Unit (X k) (F k)) (second : ∀ k, Select.Unit (Y k) (F k))
    (distinct : X i ≠ Y i) (ne : j ≠ i) {s w ε : ℝ}
    (hs : 0 < s) (hw : 0 < w) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < |δ| ∧ |δ| < ε ∧
      N (s • X i + δ • X j) + N (w • Y i - δ • X j) = N (s • X i) + N (w • Y i) ∧
      H (s • X i + δ • X j) + H (w • Y i - δ • X j) < H (s • X i) + H (w • Y i) := by
  obtain ⟨T,t,t',m,a,b,c,d,neq,tx,ty,other⟩ := common_frame bal first second distinct
  obtain ⟨G,n,undo,_⟩ := m.inverse
  obtain ⟨δ,hd,hε,primary,less⟩ := mix_exchange (cost.change_frame n) a b c d hs hw neq (other j ne).2 he
  have eu (x : V) : (H ∘ G) (T x) = H x := by simp only [Function.comp_apply, undo x]
  refine ⟨δ,hd,hε,?_,?_⟩
  · rw [← m.norm (_+_),← m.norm (_-_),← m.norm (s • X i),← m.norm (w • Y i),
      m.add_eq,m.sub,m.scalar,m.scalar,m.scalar,tx,ty]
    exact primary
  rw [← eu (_+_),← eu (_-_),← eu (s • X i),← eu (w • Y i),
    m.add_eq,m.sub,m.scalar,m.scalar,m.scalar,tx,ty]
  exact less

private theorem axial_cancel (H : V → ℝ)
    (hom : ∀ (a : ℝ) (x : V), H (a • x) = |a| * H x)
    (z : V) {c c' δ : ℝ} (hc : 0 < c) (hc' : 0 < c') (d : |δ| < min c c') :
    H (c • z - (-δ) • z) + H (c' • (-z) - (-δ) • z) = H (c • z) + H (c' • (-z)) := by
  obtain ⟨l,r⟩ := lt_min_iff.mp d
  rw [smul_neg,← neg_smul c' z,← sub_smul,← sub_smul,
    hom,hom,hom,hom,abs_of_pos hc,abs_of_neg (neg_neg_of_pos hc'),
    abs_of_pos (show 0 < c - -δ by linarith [neg_le_abs δ]),
    abs_of_neg (show -c' - -δ < 0 by linarith [le_abs_self δ])]
  ring

private theorem transfer (H : V → ℝ)
    (sym : ∀ x, H (-x) = H x)
    (hom : ∀ (a : ℝ) (x : V), H (a • x) = |a| * H x)
    (y z y' : V) {b c b' c' δ : ℝ} (hc : 0 < c) (hc' : 0 < c') (d : |δ| < min c c') :
    Delta H (b • y) (c • z) (b' • y') (c' • (-z)) ((-δ) • z) =
      H (b • y + δ • z) + H (b' • (-y') - δ • z) - (H (b • y) + H (b' • (-y'))) := by
  have sum := axial_cancel H hom z hc hc' d
  have first : b • y - (-δ) • z = b • y + δ • z := by rw [neg_smul,sub_neg_eq_add]
  have second : b' • y' - (-δ) • z = -(b' • (-y') - δ • z) := by rw [smul_neg,neg_smul,neg_sub];abel
  rw [Delta,first,second,sym,smul_neg b' y',sym]
  linarith only [sum]

variable {x y z y' z' f g h g' h' : V} {b c b' c' ε : ℝ}

private theorem improve (costH : StrictCost H) (A : Select.Tri x y z f g h) (B : Select.Tri (-x) y' z' (-f) (-g) (-h))
    (hb : 0 < b) (hc : 0 < c) (hb' : 0 < b') (hc' : 0 < c')
    (ne : y ≠ -y') (he : 0 < ε) :
    ∃ a : V, N a < ε ∧ Delta N (b • y) (c • z) (b' • y') (c' • z') a = 0 ∧
      Delta H (b • y) (c • z) (b' • y') (c' • z') a < 0 := by
  let F : Fin 3 → V := ![f,g,h]
  let X : Fin 3 → V := ![x,y,z]
  let Y : Fin 3 → V := ![x,-y',-z']
  have bal : PolarTriple F := by
    refine ⟨?_,A.sum⟩
    intro i
    fin_cases i
    · exact ⟨_,A.fst⟩
    · exact ⟨_,A.snd⟩
    exact ⟨_,A.trd⟩
  have fst (i : Fin 3) : Select.Unit (X i) (F i) := by
    fin_cases i
    · exact A.fst
    · exact A.snd
    exact A.trd
  have snd (i : Fin 3) : Select.Unit (Y i) (F i) := by
    fin_cases i
    · exact A.fst
    · simpa [Y,F] using B.snd.neg
    simpa [Y,F] using B.trd.neg
  have dif : X 1 ≠ Y 1 := ne
  have same : z' = -z := by
    have k : z = -z' := common_other bal fst snd dif (j:=2) (by decide)
    rw [k,neg_neg]
  obtain ⟨δ,_,d,cost,shorter⟩ := common_exchange costH bal fst snd dif (j:=2) (by decide) hb hb'
    (lt_min he (lt_min hc hc'))
  obtain ⟨small,tiny⟩ := lt_min_iff.mp d
  change N (b • y + δ • z) + N (b' • (-y') - δ • z) = _ at cost
  change H (b • y + δ • z) + H (b' • (-y') - δ • z) < _ at shorter
  have eu := costH.sym
  refine ⟨(-δ) • z,by rw [N_smul,A.trd.unit,mul_one,abs_neg];exact small,?_,?_⟩
  · rw [same,transfer N N_neg N_smul y z y' hc hc' tiny]
    exact sub_eq_zero.mpr cost
  rw [same,transfer H eu costH.hom y z y' hc hc' tiny]
  exact sub_neg.mpr shorter

theorem sync_local (costH : StrictCost H) (A : Select.Tri x y z f g h) (B : Select.Tri (-x) y' z' (-f) g' h')
    (hb : 0 < b) (hc : 0 < c) (hb' : 0 < b') (hc' : 0 < c') (he : 0 < ε)
    (ok : ∀ a, N a < ε → Delta N (b • y) (c • z) (b' • y') (c' • z') a = 0 →
      0 ≤ Delta H (b • y) (c • z) (b' • y') (c' • z') a) :
    (y' = -y ∧ z' = -z) ∨ (y' = -z ∧ z' = -y) := by
  have aligned {v w : V} {l k : ℝ} (D : Select.Tri (-x) v w (-f) (-g) (-h))
      (hl : 0 < l) (hk : 0 < k)
      (test : ∀ a, N a < ε → Delta N (b • y) (c • z) (l • v) (k • w) a = 0 →
        0 ≤ Delta H (b • y) (c • z) (l • v) (k • w) a) :
      v = -y ∧ w = -z := by
    constructor
    · by_contra bad
      obtain ⟨a,ha,eq,lt⟩ := improve costH A D hb hc hl hk (fun q => bad (by rw [q,neg_neg])) he
      exact lt.not_ge (test a ha eq)
    by_contra bad
    obtain ⟨a,ha,eq,lt⟩ := improve costH A.flip D.flip hc hb hk hl (fun q => bad (by rw [q,neg_neg])) he
    rw [Delta.swap] at eq lt
    exact lt.not_ge (test a ha eq)
  have rev := A.moves neg_move
  change Select.Tri (-x) (-y) (-z) (-f) (-g) (-h) at rev
  rcases rev.force_rigid B with ⟨l,k⟩|⟨l,k⟩
  · rw [← l,← k] at B
    exact .inl (aligned B hb' hc' ok)
  rw [← l,← k] at B
  have swapped := aligned B.flip hc' hb' (by
    intro a h₁
    rw [Delta.last N,Delta.last H]
    exact ok a h₁)
  exact .inr swapped.symm

theorem sync (costH : StrictCost H) (A : Select.Tri x y z f g h) (B : Select.Tri (-x) y' z' (-f) g' h')
    (hb : 0 < b) (hc : 0 < c) (hb' : 0 < b') (hc' : 0 < c')
    (ok : ∀ a, Delta N (b • y) (c • z) (b' • y') (c' • z') a = 0 →
      0 ≤ Delta H (b • y) (c • z) (b' • y') (c' • z') a) :
    (y' = -y ∧ z' = -z) ∨ (y' = -z ∧ z' = -y) :=
  sync_local costH A B hb hc hb' hc' zero_lt_one (fun a _ => ok a)

end Oct.Direct.Tie

#print axioms Oct.Direct.Tie.common_exchange
#print axioms Oct.Direct.Tie.sync_local
