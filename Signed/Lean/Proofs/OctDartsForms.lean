import OctSoloCorner

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One.Darts
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

structure Values where
  x : Alg
  y : Alg
  t : Pair
  m : Alg
  d : Alg
  deriving DecidableEq

def unitCell : Values := ⟨(1,0),(1,0),0,(1,0),(1,0)⟩

/-- Code 10 repeats code 6 for a second experiment at site 2.
They give the same reflected coordinates because 10 % 4 = 6 % 4. -/
def value : ℕ → ℕ → Values
  | 1, 0 => ⟨(65,136),(360,-48),((-127,205),(127,12)),(-230,320),(217,0)⟩
  | 3, 0 => ⟨(128,86),(830,-456),((-257,216),(-298,602)),(-1269,1041),(199,0)⟩
  | 5, 1 => ⟨(22,6),(12,16),((-18,-21),(40,15)),(36,-10),(20,0)⟩
  | 6, 0 => ⟨(50,10),(84,-20),((-70,-37),(78,11)),(-154,144),(46,0)⟩
  | 10, 2 => ⟨(188,-20),(124,36),((-141,-19),(37,110)),(-76,126),(102,0)⟩
  | _, _ => unitCell

def specialCell (g i : ℕ) := (g=1 ∧ i=0) ∨ (g=3 ∧ i=0) ∨ (g=5 ∧ i=1) ∨ (g=6 ∧ i=0) ∨ (g=10 ∧ i=2)

variable {p : Config} {g i j k n t u : ℕ} {env : Env} {b : Bool}

def rate (g i : ℕ) := val (value g i).m / val (value g i).d

theorem positive (g i : ℕ) : 0 < val (value g i).d := by
  apply active_pos
  unfold value
  split <;> decide +kernel

theorem unit_case (h : ¬ specialCell g i) : rate g i = 1 := by
  unfold specialCell at h
  have v : value g i = unitCell := by
    unfold value
    split <;> first | rfl | tauto
  simp [rate,v,unitCell,val]

theorem greater (h : specialCell g i) : 1 < rate g i := by
  apply (one_lt_div (positive g i)).mpr
  rw [← sub_pos,← val_sub]
  apply active_pos
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

def farRow (g i j n : ℕ) : Form :=
  let r := value g i
  ⟨0,-prod r.d (projection g i true j n),-prod r.d (normal n).1,
    -prod r.d (normal n).2,prod (sint 10) r.m⟩

theorem far_eq (j n : ℕ) :
    Form.test p (farRow g i j n) =
      val (value g i).d * (2*(rate g i * (5*p.d)) - see n (atPt g i p true j)) := by
  have h := (positive g i).ne'
  simp only [farRow,Form.test,vzero,val_neg,val_prod,val_int,read_projection,
    see,atPt,ite_true,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,rate]
  field_simp
  ring

def required (g i : ℕ) (b : Bool) :=
  if g = 6 ∧ i = 2 ∧ b = false then 2 :: corners else corners

theorem required_tips {j : ℕ} (mem : j ∈ required g i b) : j ∈ tips := by
  unfold required at mem
  split at mem <;> simp [tips,corners] at mem ⊢ <;> omega

def possible (g i : ℕ) (p : Config) : Ask → ℕ → Prop
  | .far j, n => j ∈ tips → Form.test p (farRow g i j n) ≤ 0 ∧
      2*N (atPt g i p true j) ≤ see n (atPt g i p true j)
  | .hit b j, k => j ∈ required g i b → ∀ n, n < 16 →
      ∃ u ∈ ends k, Form.test p (diagram g i b j n u) ≤ 0

def available (g i : ℕ) (p : Config) (env : Env) :=
  ∀ q, ∃ u ∈ env q, possible g i p q u

def listed (g i : ℕ) : Row → Form
  | .rad b => radius b
  | .tip j n => farRow g i j n
  | .arm b j n t => (diagram g i b j n t).scale (value g i).d

def permitted (g i : ℕ) (env : Env) : Row → Bool
  | .rad _ => true
  | .tip j n => decide (j ∈ tips) && decide (env (.far j) = [n])
  | .arm b j n t =>
    decide (j ∈ required g i b) && decide (n < 16) &&
    (env (.hit b j)).all fun k => (ends k).all fun u =>
      between (projection g i (!b) u n) (projection g i (!b) t n)

theorem row_sound (good : p.pos) (op : available g i p env) (z : Row) (ok : permitted g i env z) :
    Form.test p (listed g i z) ≤ 0 := by
  cases z with
  | rad b =>
    obtain ⟨a,c,_⟩ := good
    cases b <;> norm_num [listed,radius,Form.test,val] <;> linarith
  | tip j n =>
    simp only [permitted,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨l,mem,h⟩ := op (.far j)
    rw [ok.2,List.mem_singleton] at mem
    subst l
    exact (h ok.1).1
  | arm b j n t =>
    simp only [permitted,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨l,mem,h⟩ := op (.hit b j)
    obtain ⟨u,hu,w⟩ := h ok.1.1 n ok.1.2
    rw [listed,test_scale]
    apply mul_nonpos_of_nonneg_of_nonpos (positive g i).le
    exact le_trans (monotone_target good (between_sound (ok.2 l mem u hu))) w


end Oct.One.Darts
#print axioms Oct.One.Darts.row_sound
#print axioms Oct.One.Darts.greater
#print axioms Oct.One.Darts.far_eq
