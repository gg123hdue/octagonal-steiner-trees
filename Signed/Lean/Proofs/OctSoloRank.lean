import OctSoloForms

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

def pack : List Alg → List Form → Form
  | c::cs, m::ms => (m.scale c).plus (pack cs ms)
  | _, _ => nullForm

variable {p : Config} {a b : List Alg} {s : List Form}

theorem pack_nonpos (acts : ∀ m ∈ s, Form.test p m ≤ 0)
    (nn : ∀ z ∈ a, 0 ≤ val z) :
    Form.test p (pack a s) ≤ 0 := by
  induction a generalizing s with
  | nil => simp [pack,test_null]
  | cons z l ih =>
    cases s with
    | nil => simp [pack,test_null]
    | cons m s =>
      rw [pack,test_plus,test_scale]
      rw [List.forall_mem_cons] at acts nn
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos nn.1 acts.1) (ih acts.2 nn.2)

theorem pack_rigid (acts : ∀ m ∈ s, Form.test p m ≤ 0)
    (pos : ∀ z ∈ a, 0 < val z) (full : s.length ≤ a.length)
    (h : Form.test p (pack a s)=0) : ∀ m ∈ s, Form.test p m = 0 := by
  induction a generalizing s with
  | nil => simp at full; simp [full]
  | cons z l ih =>
    cases s with
    | nil => simp
    | cons m s =>
      rw [pack,test_plus,test_scale] at h
      rw [List.forall_mem_cons] at acts pos ⊢
      have tail := pack_nonpos acts.2 (fun x hx => (pos.2 x hx).le)
      have eq : Form.test p m = 0 := by
        by_contra bad
        have : val z * Form.test p m < 0 :=
          mul_neg_of_pos_of_neg pos.1 (lt_of_le_of_ne acts.1 bad)
        linarith
      rw [eq,mul_zero,zero_add] at h
      exact ⟨eq,ih acts.2 pos.2 (by simpa using full) h⟩

theorem pack_zero (a : List Alg) (zero : ∀ m ∈ s, Form.test p m = 0) :
    Form.test p (pack a s)=0 := by
  induction a generalizing s with
  | nil => simp [pack,test_null]
  | cons z l ih =>
    cases s with
    | nil => simp [pack,test_null]
    | cons m s =>
      rw [List.forall_mem_cons] at zero
      rw [pack,test_plus,test_scale,zero.1,ih zero.2,mul_zero,zero_add]

def rare : List Form :=
 [⟨(-64,0),0,(2,-2),(2,0),(-10,0)⟩,
  ⟨0,(32,16),(-2,2),(-2,0),(18,-5)⟩,
  ⟨0,(32,-64),(-2,2),(2,0),(18,-5)⟩,
  ⟨(64,-32),(0,16),(2,0),(-2,2),(-10,0)⟩,
  ⟨0,(16,8),(0,-1),(0,-1),(-10,0)⟩]

def cost : List Alg := [(2,-1),(7,-3),(3,3),(2,0),(14,-4)]
def active (z : Alg) := between (sint 1) (prod (sint 100) z)

theorem active_pos {z : Alg} (h : active z) : 0 < val z := by
  have b := between_sound h
  norm_num [val_prod] at b
  linarith

theorem shape_of_rare (h : ∀ m ∈ rare, Form.test p m ≤ 0) : shape 5 1 p := by
  have zero := pack_rigid (a:=cost) h
    (fun z hz => active_pos (List.all_eq_true.mp (show cost.all active from by decide +kernel) z hz))
    (by decide +kernel) (by rw [show pack cost rare = nullForm by decide +kernel,test_null])
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · have eq := pack_zero [(-2,0),(-2,-1),0,(2,1),(4,0)] zero
    rw [show pack [(-2,0),(-2,-1),0,(2,1),(4,0)] rare =
      ⟨(192,0),0,0,0,(-66,-18)⟩ by decide +kernel] at eq
    norm_num [Form.test,val] at eq
    linarith only [eq]
  · have eq := pack_zero [(4,-2),(8,-6),0,(4,0),(16,-8)] zero
    rw [show pack [(4,-2),(8,-6),0,(4,0),(16,-8)] rare =
      ⟨0,(192,0),0,0,(-36,-48)⟩ by decide +kernel] at eq
    norm_num [Form.test,val] at eq
    linarith only [eq]
  · have eq := pack_zero [(1,-1),(3,1),0,(0,-1),(-2,-4)] zero
    rw [show pack [(1,-1),(3,1),0,(0,-1),(-2,-4)] rare =
      ⟨0,0,(12,0),0,(54,63)⟩ by decide +kernel] at eq
    norm_num [Form.test,val] at eq
    linarith only [eq]
  · have eq := pack_zero [(-1,2),(-5,0),0,(2,3),(2,2)] zero
    rw [show pack [(-1,2),(-5,0),0,(2,3),(2,2)] rare =
      ⟨0,0,0,(12,0),(-120,-45)⟩ by decide +kernel] at eq
    norm_num [Form.test,val] at eq
    linarith only [eq]

end Oct.One
#print axioms Oct.One.shape_of_rare
