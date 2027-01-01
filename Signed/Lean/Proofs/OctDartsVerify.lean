import OctDartsRank

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One.Darts
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

def siteRow : Row → Bool
  | .tip _ _ => true
  | _ => false

def tight (g i : ℕ) (w : List Alg) (L : List Row) :=
  let M := L.map (listed g i)
  w.all active && decide (M.length ≤ w.length) && decide (pack w M = nullForm) &&
    L.any siteRow && (decide (value g i = unitCell) || fullRank (value g i) M)

def proven (g i : ℕ) (env : Env) (w : List Alg) (L : List Row) :=
  let forms := L.map (listed g i)
  L.all (permitted g i env) &&
    ((w.all side && (pack w forms).hard) || tight g i w L)

def outcome (g i : ℕ) (p : Config) :=
  (∃ j ∈ tips, N (atPt g i p true j) ≤ rate g i * (5*p.d)) ∧
  (specialCell g i → fixedShape (value g i) p)

variable {p : Config} {g i j n : ℕ} {env : Env} {w : List Alg} {L : List Row}

theorem reached (op : available g i p env)
    (ok : permitted g i env (.tip j n)) (eq : Form.test p (farRow g i j n) = 0) :
    ∃ j ∈ tips, N (atPt g i p true j) ≤ rate g i * (5*p.d) := by
  simp only [permitted,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨l,mem,h⟩ := op (.far j)
  rw [ok.2,List.mem_singleton] at mem
  subst l
  refine ⟨j,ok.1,?_⟩
  rw [far_eq] at eq
  have u := (mul_eq_zero.mp eq).resolve_left (positive _ _).ne'
  linarith only [u,(h ok.1).2]

theorem nonunit (sp : specialCell g i) : value g i ≠ unitCell := by
  intro h
  have a := greater sp
  norm_num [rate,h,unitCell,val] at a

theorem proven_sound (hp : p.pos) (op : available g i p env) (h : proven g i env w L) :
    outcome g i p := by
  simp only [proven,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true] at h
  have acts : ∀ m ∈ L.map (listed g i), Form.test p m ≤ 0 := by
    intro m hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    exact row_sound hp op z (h.1 z hz)
  rcases h.2 with ⟨ok,hard⟩ | t
  · exact (hard_false hp.2.2 hard (pack_nonpos acts (fun x hx => side_sound (ok x hx)))).elim
  simp only [tight,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true] at t
  obtain ⟨⟨⟨⟨pos,len⟩,nul⟩,⟨r,mem,use⟩⟩,either⟩ := t
  have eq := pack_rigid (a:=w) acts (fun x hx => active_pos (pos x hx)) len
    (by rw [nul,test_null])
  refine ⟨?_,fun sp => detected (either.resolve_left (nonunit sp)) eq⟩
  cases r with
  | tip j n => exact reached op (h.1 _ mem) (eq _ (List.mem_map_of_mem mem))
  | rad b => simp [siteRow] at use
  | arm b j n t => simp [siteRow] at use

def verify (g i : ℕ) : ℕ → Env → Plan → Bool
  | 0, _, _ => false
  | _+1, e, .leaf weights rows => proven g i e weights rows
  | k+1, e, .fork q parts =>
    ((e q).all fun v => parts.any fun t => decide (v ∈ t.1)) &&
    (parts.all fun t => verify g i k (put e q t.1) t.2)

theorem checked {t : Plan} (hp : p.pos) (op : available g i p env) (h : verify g i n env t) :
    outcome g i p := by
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

end Oct.One.Darts
#print axioms Oct.One.Darts.checked
