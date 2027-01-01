import OctSoloOrient

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

def index (e : Bool) (j : ℕ) :=
  if e then (if j < 6 then 5-j else 15-j) else j

theorem tip_index (e : Bool) : ∀ j ∈ tips, index e j ∈ tips := by
  cases e <;> decide +kernel

theorem corner_index (e : Bool) : ∀ j ∈ corners, index e j ∈ corners := by
  cases e <;> decide +kernel

theorem reverse_index : ∀ j ∈ tips, ∃ i < 3, ∃ e, j=index e i := by
  intro j hj
  simp only [tips,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,by decide,false,rfl⟩
  · exact ⟨1,by decide,false,rfl⟩
  · exact ⟨2,by decide,false,rfl⟩
  · exact ⟨2,by decide,true,rfl⟩
  · exact ⟨1,by decide,true,rfl⟩
  · exact ⟨0,by decide,true,rfl⟩

theorem point_index (e : Bool) {j : ℕ} (hj : j < 10) :
    (fid (index e j)).pt = (fid (index e 0)).pt + sign e (fid j).pt := by
  have eq : raw (index e j) = raw (index e 0) + if e then -raw j else raw j := by
    interval_cases j <;> cases e <;> decide +kernel
  have read := congrArg readV eq
  have f := congrArg Prod.fst read
  have g := congrArg Prod.snd read
  cases e <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true,read_add,read_neg,
    raw_eq] at f g ⊢ <;> ext <;>
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at f g ⊢ <;> linarith

def keys : List ℕ := [0,1,2,3,4,5,6,7,8]

theorem allkeys (e : Bool) : ∀ m ∈ allRods, ∃ k ∈ keys,
    m.1 ∈ (ends k).map (index e) ∧ m.2 ∈ (ends k).map (index e) := by
  cases e <;> decide +kernel

theorem keyLt : ∀ k ∈ keys, ∀ i ∈ ends k, i<10 := by decide +kernel

variable {F : V → V} {x y z w : Plane} {a : Block}

def rel (F : V → V) (z x : Plane) := F (x.pt-z.pt)

theorem rel_cost (m : Move F) (z x y : Plane) :
    N (rel F z x-rel F z y) = dist x y := by
  rw [rel,rel,← m.sub,sub_sub_sub_cancel_right,m.norm,Plane.dist_def]

theorem interpolate (m : Move F) (z x y : Plane) (n : ℕ) (t : ℝ) :
    see n (rel F z (Plane.segmentMap x y t)) =
      (1-t)*see n (rel F z x) + t*see n (rel F z y) := by
  simp only [rel,Plane.segmentMap,m.add_eq,m.sub,m.scalar,see,Prod.fst_add,
    Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem dominant_end (m : Move F) (h : w ∈ Plane.chords.join x y) (z : Plane) (n : ℕ) :
    see n (rel F z w) ≤ see n (rel F z x) ∨ see n (rel F z w) ≤ see n (rel F z y) := by
  obtain ⟨t,⟨l,u⟩,rfl⟩ := h
  rw [interpolate m]
  rcases le_total (see n (rel F z x)) (see n (rel F z y)) with h|h
  · exact .inr (by linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr u)])
  exact .inl (by linarith only [mul_le_mul_of_nonneg_left h l])

theorem targets (m : Move F) (e : Bool) (h : w ∈ part a) (z : Plane) :
    ∃ k ∈ keys, ∀ n, ∃ j ∈ ends k,
      see n (rel F z w) ≤ see n (rel F z (a.place (fid (index e j)))) := by
  obtain ⟨p,hp,hz⟩ := h
  rw [coded_rods] at hp
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
  obtain ⟨k,hk,ha,hb⟩ := allkeys e d hd
  obtain ⟨l,hl,al⟩ := List.mem_map.mp ha
  obtain ⟨r,hr,ar⟩ := List.mem_map.mp hb
  refine ⟨k,hk,fun n => ?_⟩
  change w ∈ Plane.chords.join (a.place (fid d.1)) (a.place (fid d.2)) at hz
  rcases dominant_end m hz z n with a|a
  · exact ⟨l,hl,by rw [al];exact a⟩
  exact ⟨r,hr,by rw [ar];exact a⟩

end Oct.One
#print axioms Oct.One.targets
