import OctLatticeCore
import BridgeAtlas

/-!
Turning residues along actual signed pure trees, including the closing path.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Bridge
open Bridge.Tree

/-- The entry of the next leaf is turned by four relative to a path
oriented through both leaves. -/
def Fits (a b t : ℕ) : Prop := (b+t)%8 = (a+4)%8

inductive Track : ℕ → ℕ → List ℕ → List ℕ → Prop
  | one (d : ℕ) : Track d d [d] []
  | join {a b c d t : ℕ} {xs ys u v : List ℕ} :
      Track a b xs u → Track c d ys v → Fits b c t →
        Track a d (xs++ys) (u++t::v)

theorem Track.size {a d : ℕ} {xs u : List ℕ} (tr : Track a d xs u) :
    xs.length = u.length+1 := by
  induction tr with
  | one => rfl
  | join _ _ _ h g => rw [List.length_append,List.length_append,List.length_cons]; omega

def rootBearing (b : Bool) (c : ℕ) := if b then 3*c else reverseDir (3*c)

theorem turn_codes {c l u : ℕ} (b : Bool)
    (hc : c < 3) (hl : l=(c+1)%3) (hu : u=(c+2)%3) :
    (rootBearing (!b) l + turnL c)%8 = (rootBearing b c)%8 ∧
    (rootBearing (!b) u)%8 = (rootBearing b c + turnR c)%8 ∧
    Fits (rootBearing (!b) l) (rootBearing (!b) u) (turnM c) := by
  subst l u
  have e : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases e with rfl|rfl|rfl <;> cases b <;> unfold Fits <;> decide

variable {s : ℝ} {k : ℕ} {f : Frame r s k} {b : Bool} {x y : Bridge.Tree ℝ}

theorem tracked (h : x.Pure f b) :
    ∃ a d, Track a d (x.heads b) x.turns ∧
      (a+x.enter)%8 = (rootBearing b x.col)%8 ∧
      d%8 = (rootBearing b x.col+x.leave)%8 := by
  induction x generalizing b with
  | mark c i => exact ⟨_,_,.one _,rfl,rfl⟩
  | joint c z m n l u il iu =>
    obtain ⟨hc,hl,hu,_,_,_,_,pl,pu⟩ := h
    obtain ⟨a,d,lh,al,dl⟩ := il pl
    obtain ⟨d',a',uh,au,du⟩ := iu pu
    obtain ⟨cl,cr,cm⟩ := turn_codes b hc hl hu
    unfold Fits at cm
    refine ⟨a,a',Track.join lh uh ?_,?_,?_⟩
    · unfold Fits; omega
    · rw [enter,col]; omega
    · rw [leave,col]; omega

def ledger (x y : Bridge.Tree ℝ) := x.turns++(x.leave+y.enter)::y.turns
def closing (x y : Bridge.Tree ℝ) := y.leave+x.enter

theorem cyclic_track (hl : x.Pure f true) (hu : y.Pure f false) (hc : x.col=y.col) :
    ∃ a d, Track a d (x.heads true++y.heads false) (ledger x y) ∧ Fits d a (closing x y) := by
  obtain ⟨a,b,lh,al,dl⟩ := tracked hl
  obtain ⟨c,d,uh,au,du⟩ := tracked hu
  rw [hc] at al dl
  simp only [rootBearing,reverseDir,ite_true,Bool.false_eq_true,ite_false] at al dl au du
  refine ⟨a,d,Track.join lh uh ?_,?_⟩
  · unfold Fits; omega
  · unfold Fits closing; omega

theorem turn_weights {c l u : ℕ} (hc : c < 3) (hl : l=(c+1)%3) (hu : u=(c+2)%3) :
    3*turnL c + l = 4+c ∧ 3*turnR c + c = 4+u ∧ 3*turnM c + u = 4+l ∧
    turnL c + turnR c + turnM c = 4 := by
  subst l u
  have e : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases e with rfl|rfl|rfl <;> decide

/-- The first and last edge colours pay the endpoint corrections.
An internal path has a colour error of at most two. -/
theorem estimate (h : x.Pure f b) :
    3*x.enter ≤ 4*(x.count-1)+x.col ∧
    3*x.leave+x.col ≤ 4*(x.count-1)+2 ∧
    x.turns.sum+x.enter+x.leave = 4*(x.count-1) ∧
    ∀ t ∈ x.turns, 3*t ≤ 4*(x.count-1)+2 := by
  induction x generalizing b with
  | mark c i =>
    have hc : c < 3 := h
    simp [enter,leave,turns,col,count,labels]
    omega
  | joint c z m n l u il iu =>
    obtain ⟨hc,hl,hu,_,_,_,_,pl,pu⟩ := h
    obtain ⟨al,dl,sl,tl⟩ := il pl
    obtain ⟨au,du,su,tu⟩ := iu pu
    obtain ⟨cl,cr,cm,cs⟩ := turn_weights hc hl hu
    have ln := l.count_pos
    have un := u.count_pos
    simp only [enter,leave,col,turns,count_join,List.sum_append,List.sum_cons]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro t ht
    rcases List.mem_append.mp ht with hg|hg
    · have := tl _ hg
      omega
    rcases List.mem_cons.mp hg with rfl|hg
    · omega
    · have := tu _ hg
      omega

theorem total_turns (hl : x.Pure f true) (hu : y.Pure f false) :
    (ledger x y).sum + closing x y = 4*(x.count+y.count-2) := by
  have sx := (estimate hl).2.2.1
  have sy := (estimate hu).2.2.1
  have nx := x.count_pos
  have ny := y.count_pos
  rw [ledger,List.sum_append,List.sum_cons,closing]
  omega

theorem short_turns (hl : x.Pure f true) (hu : y.Pure f false) (hc : x.col=y.col)
    (hn : x.count+y.count ≤ 8) : (∀ t ∈ ledger x y, t ≤ 8) ∧ closing x y ≤ 8 := by
  obtain ⟨ax,dx,_,tx⟩ := estimate hl
  obtain ⟨ay,dy,_,ty⟩ := estimate hu
  have nx := x.count_pos
  have ny := y.count_pos
  refine ⟨?_,by unfold closing; omega⟩
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · have := tx _ h
    omega
  rcases List.mem_cons.mp h with rfl|h
  · omega
  · have := ty _ h
    omega

theorem Fits.le {a b t u : ℕ} (h : Fits a b t) (h' : Fits a b u)
    (zero : 0 < u) (bound : t ≤ 8) : t ≤ u := by
  unfold Fits at h h'
  omega

variable {t : ℝ} {G : Geometry r t k}

theorem gap_residue {i : ℕ} (lo : 1 ≤ i) (hi : i < G.M.m) :
    Fits (G.dir i) (G.dir (i+1)) (G.angle i) := by
  obtain ⟨a,b,_,e⟩ := G.gap lo hi
  unfold Fits
  omega

def lastGap (G : Geometry r t k) := 1 + G.front G.M.m + G.back 1

theorem last_residue (hm : 1 ≤ G.M.m) :
    Fits (G.dir G.M.m) (G.dir 1) (lastGap G) := by
  have a := G.ray G.M.m hm le_rfl
  have b := G.ray 1 le_rfl hm
  have ray : 1 ∈ G.M.star G.M.m := by rw [G.shape _ hm le_rfl,nextAt,ite_eq_left rfl]; simp
  have rev := G.M.opposite ray k
  have end' := G.M.fanEnd k 1 (x:=nextAt G.M.m 1) (y:=prevAt G.M.m 1)
    (mid:=G.middle 1) (p:=[]) (q:=[]) (by simp [G.shape 1 le_rfl hm])
  have deep := G.inside 1 le_rfl hm
  rw [nextAt,ite_eq_left rfl] at a
  rw [prevAt,ite_eq_left rfl,rev] at end'
  unfold Fits lastGap Geometry.back Geometry.fan
  omega

end
end Oct.Lattice
