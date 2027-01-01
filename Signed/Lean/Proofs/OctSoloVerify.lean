import OctSoloRows

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

def proven (g i : ℕ) (env : Env) (w : List Alg) (L : List Row) : Bool :=
  let forms := L.map (Row.form g i)
  L.all (trusted g i env) &&
    ((w.all side && (pack w forms).hard) ||
      (decide (g=5) && decide (i=1) && decide (forms=rare)))

variable {p : Config} {g i n : ℕ} {env : Env} {w : List Alg} {L : List Row}

theorem proven_sound (hp : p.pos) (op : Open g i p env) (h : proven g i env w L) :
    shape g i p := by
  simp only [proven,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have acts : ∀ m ∈ L.map (Row.form g i), Form.test p m ≤ 0 := by
    intro m hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    exact row_sound hp op z (h.1 z hz)
  rcases h.2 with ⟨ok,hard⟩ | ⟨⟨rfl,rfl⟩,rarely⟩
  · exact (hard_false hp.2.2 hard (pack_nonpos acts (fun x hx => side_sound (ok x hx)))).elim
  rw [rarely] at acts
  exact shape_of_rare acts

inductive Plan where
  | leaf (w : List Alg) (L : List Row)
  | fork (q : Ask) (children : List (List ℕ × Plan))

def put (env : Env) (q : Ask) (S : List ℕ) : Env :=
  fun z => if z=q then S else env z

def verify (g i : ℕ) : ℕ → Env → Plan → Bool
  | 0, _, _ => false
  | _+1, e, .leaf weights rows => proven g i e weights rows
  | k+1, e, .fork q parts =>
    ((e q).all fun v => parts.any fun t => decide (v ∈ t.1)) &&
    (parts.all fun t => verify g i k (put e q t.1) t.2)

theorem checked {t : Plan} (hp : p.pos) (op : Open g i p env) (h : verify g i n env t) :
    shape g i p := by
  induction n generalizing t env with
  | zero => simp [verify] at h
  | succ n ih =>
    cases t with
    | leaf weights rows => exact proven_sound hp op (show proven g i env weights rows from h)
    | fork q parts =>
      rw [verify,Bool.and_eq_true] at h
      obtain ⟨v,hv,live⟩ := op q
      obtain ⟨s,hs,has⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1 v hv)
      refine ih ?_ (List.all_eq_true.mp h.2 s hs)
      intro z
      by_cases same : z=q
      · subst z
        exact ⟨v,by simpa [put] using has,live⟩
      simpa [put,same] using op z

end Oct.One
#print axioms Oct.One.checked
