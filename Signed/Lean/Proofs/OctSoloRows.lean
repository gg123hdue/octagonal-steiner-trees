import OctSoloRank

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

def corners : List ℕ := [0,1,4,5]
def rods9 : List (ℕ×ℕ) :=
  [(6,7),(7,8),(8,9),(6,1),(7,2),(8,3),(9,4),(0,6),(5,9)]

def ends (k : ℕ) : List ℕ :=
  let e := rods9[k]?.getD (0,0)
  [e.1,e.2]

def normal : ℕ → Pair
  | 0 => ((2,0),(-2,2)) | 1 => ((-2,2),(2,0))
  | 2 => ((2,0),(2,-2)) | 3 => ((-2,2),(-2,0))
  | 4 => ((-2,0),(-2,2)) | 5 => ((2,-2),(2,0))
  | 6 => ((-2,0),(2,-2)) | 7 => ((2,-2),(-2,0))
  | 8 => ((2,0),0) | 9 => ((0,1),(0,1)) | 10 => (0,(2,0))
  | 11 => ((0,-1),(0,1)) | 12 => ((-2,0),0) | 13 => ((0,-1),(0,-1))
  | 14 => (0,(-2,0)) | _ => ((0,1),(0,-1))

def turnraw (w : Pair) : Pair :=
  (prod (0,1) (w.1-w.2),prod (0,1) (w.1+w.2))

def permute (g : ℕ) (v : Pair) : Pair :=
  let w := if g<4 then v else (v.1,-v.2)
  let t := (-w.2,w.1)
  match g%4 with
  | 0 => w+w
  | 1 => turnraw w
  | 2 => t+t
  | _ => turnraw t

def cardPt (g i : ℕ) (b : Bool) (j : ℕ) : Pair :=
  if b then permute g (raw j) else raw j+raw j-(raw i+raw i)

def scalar (p n : Pair) : Alg := prod p.1 n.1 + prod p.2 n.2

def projection (g i : ℕ) (b : Bool) (j n : ℕ) :=
  scalar (cardPt g i b j) (normal n)

def diagram (g i : ℕ) (b : Bool) (j n t : ℕ) : Form :=
  let u := projection g i b j n
  let v := projection g i (!b) t n
  let h := normal n
  if b then ⟨-v,u,h.1,h.2,(-10,0)⟩ else ⟨u,-v,-h.1,-h.2,(-10,0)⟩

def separation (g i j n : ℕ) : Form :=
  ⟨0,-projection g i true j n,-(normal n).1,-(normal n).2,(18,-5)⟩

def radius (b : Bool) : Form :=
  if b then ⟨0,(-1,0),0,0,0⟩ else ⟨(-1,0),0,0,0,0⟩

inductive Ask where
  | far (j : ℕ)
  | hit (b : Bool) (j : ℕ)
  deriving DecidableEq

abbrev Env := Ask → List ℕ

def init : Env
  | .far _ => [0,1,2,3,4,5,6,7]
  | .hit _ _ => [0,1,2,3,4,5,6,7,8]

def option (g i : ℕ) (p : Config) : Ask → ℕ → Prop
  | .far j, n => j ∈ tips → Form.test p (separation g i j n) ≤ 0
  | .hit b j, k => j ∈ corners → ∀ n, n < 16 →
      ∃ u ∈ ends k, Form.test p (diagram g i b j n u) ≤ 0

def Open (g i : ℕ) (p : Config) (env : Env) :=
  ∀ q, ∃ u ∈ env q, option g i p q u

def Config.pos (p : Config) := 0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 < p.d

inductive Row where
  | rad (b : Bool)
  | tip (j n : ℕ)
  | arm (b : Bool) (j n t : ℕ)

def Row.form (g i : ℕ) : Row → Form
  | .rad b => radius b
  | .tip j n => separation g i j n
  | .arm b j n t => diagram g i b j n t

def trusted (g i : ℕ) (env : Env) : Row → Bool
  | .rad _ => true
  | .tip j n => decide (j ∈ tips) && decide (env (.far j) = [n])
  | .arm b j n t =>
    decide (j ∈ corners) && decide (n < 16) &&
    (env (.hit b j)).all fun k => (ends k).all fun u =>
      between (projection g i (!b) u n) (projection g i (!b) t n)

variable {p : Config} {g i j k n t u : ℕ} {env : Env} {b : Bool}

theorem monotone_target (good : p.pos)
    (h : val (projection g i (!b) u n) ≤ val (projection g i (!b) t n)) :
    Form.test p (diagram g i b j n t) ≤ Form.test p (diagram g i b j n u) := by
  cases b <;> simp only [diagram,Bool.not_true,Bool.not_false,ite_true,Form.test,val_neg,
      Bool.false_eq_true,ite_false] at h ⊢
  · linarith only [mul_le_mul_of_nonneg_right h good.2.1]
  · linarith only [mul_le_mul_of_nonneg_right h good.1]

theorem row_sound (good : p.pos) (op : Open g i p env) (z : Row) (ok : trusted g i env z) :
    Form.test p (Row.form g i z) ≤ 0 := by
  cases z with
  | rad b =>
    obtain ⟨a,c,_⟩ := good
    cases b <;> norm_num [Row.form,radius,Form.test,val] <;> linarith
  | tip j n =>
    simp only [trusted,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨l,mem,h⟩ := op (.far j)
    rw [ok.2,List.mem_singleton] at mem
    subst l
    exact h ok.1
  | arm b j n t =>
    simp only [trusted,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨l,mem,h⟩ := op (.hit b j)
    obtain ⟨u,hu,w⟩ := h ok.1.1 n ok.1.2
    exact le_trans (monotone_target good (between_sound (ok.2 l mem u hu))) w

end Oct.One
#print axioms Oct.One.row_sound
