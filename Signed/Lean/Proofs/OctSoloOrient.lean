import OctSoloVisible

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

/-- The relative orientation, up to the half-turn of the second model. -/
def hand (g : ℕ) (v : V) : V := if g<4 then v else (v.1,-v.2)
def act (g : ℕ) (v : V) : V :=
  let w := hand g v
  let t := (-w.2,w.1)
  match g%4 with
  | 0 => w
  | 1 => Oct.Lattice.turn w
  | 2 => t
  | _ => Oct.Lattice.turn t

theorem action (g j : ℕ) :
    readV (permute g (raw j)) = (16:ℝ) • act g (fid j).pt := by
  have key (w : Pair) : readV (turnraw w) = (2:ℝ) • Oct.Lattice.turn (readV w) := by
    simp only [readV,turnraw,val_prod,val_sub,val_add]
    ext <;> norm_num [Oct.Lattice.turn,u,val] <;> ring
  let v := if g<4 then raw j else ((raw j).1,-(raw j).2)
  have hv : readV v = (8:ℝ) • hand g (fid j).pt := by
    unfold v hand
    split
    · exact raw_eq j
    have h := raw_eq j
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    simp only [readV,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at a b ⊢
    rw [val_neg,a,b]
    ext <;> simp
  have ht : readV (-v.2,v.1) =
      (8:ℝ) • (-(hand g (fid j).pt).2,(hand g (fid j).pt).1) := by
    have a := congrArg Prod.fst hv
    have b := congrArg Prod.snd hv
    simp only [readV,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at a b ⊢
    rw [val_neg,a,b]
    ext <;> simp
  have res : g%4<4 := Nat.mod_lt _ (by decide)
  unfold permute act
  change readV (match g%4 with
    | 0 => v+v | 1 => turnraw v | 2 => (-v.2,v.1)+(-v.2,v.1) | _ => turnraw (-v.2,v.1)) = _
  generalize g%4 = k at res ⊢
  interval_cases k <;> simp only [read_add,key,hv,ht] <;>
    ext <;> simp [Oct.Lattice.turn] <;> ring

theorem spincoords (k : ℕ) (hk : k < 8) (v : V) :
    spin k v = match k with
      | 0 => v | 1 => cw v | 2 => (v.2,-v.1) | 3 => cw (v.2,-v.1)
      | 4 => -v | 5 => -(cw v) | 6 => -(v.2,-v.1) | _ => Oct.Lattice.turn v := by
  interval_cases k
  · rfl
  · rfl
  · exact spin_two v
  · exact congrArg cw (spin_two v)
  · exact spin_four v
  · change spin (4+1) v=_
    rw [spin_sum,spin_four];rfl
  · change spin (4+2) v = -(v.2,-v.1)
    rw [spin_sum,spin_four,spin_two]
  · exact spin_seven v

def sign (e : Bool) (v : V) := if e then -v else v

theorem action_complete {f : V → V} (m : Move f) :
    ∃ g < 8, ∃ b : Bool, ∀ v, f v = sign b (act g v) := by
  obtain ⟨k,e,h,hf⟩ := m.frame
  cases e <;> interval_cases k
  · refine ⟨0,by decide,false,?_⟩
    intro v
    rw [hf,spincoords 0 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror]
  · refine ⟨3,by decide,true,?_⟩
    intro v
    rw [hf,spincoords 1 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror] <;> ring
  · refine ⟨2,by decide,true,?_⟩
    intro v
    rw [hf,spincoords 2 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror]
  · refine ⟨1,by decide,true,?_⟩
    intro v
    rw [hf,spincoords 3 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror] <;> ring
  · refine ⟨0,by decide,true,?_⟩
    intro v
    rw [hf,spincoords 4 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror]
  · refine ⟨3,by decide,false,?_⟩
    intro v
    rw [hf,spincoords 5 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror] <;> ring
  · refine ⟨2,by decide,false,?_⟩
    intro v
    rw [hf,spincoords 6 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror]
  · refine ⟨1,by decide,false,?_⟩
    intro v
    rw [hf,spincoords 7 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror]
  · refine ⟨6,by decide,true,?_⟩
    intro v
    rw [hf,spincoords 0 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror]
  · refine ⟨5,by decide,true,?_⟩
    intro v
    rw [hf,spincoords 1 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror] <;> ring
  · refine ⟨4,by decide,true,?_⟩
    intro v
    rw [hf,spincoords 2 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror]
  · refine ⟨7,by decide,false,?_⟩
    intro v
    rw [hf,spincoords 3 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror]
    ring
  · refine ⟨6,by decide,false,?_⟩
    intro v
    rw [hf,spincoords 4 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror]
  · refine ⟨5,by decide,false,?_⟩
    intro v
    rw [hf,spincoords 5 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror] <;> ring
  · refine ⟨4,by decide,false,?_⟩
    intro v
    rw [hf,spincoords 6 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror]
  · refine ⟨7,by decide,true,?_⟩
    intro v
    rw [hf,spincoords 7 (by decide)]
    ext <;> norm_num [sign,act,hand,cw,Oct.Lattice.turn,reflect,mirror] <;> ring

end Oct.One
#print axioms Oct.One.action
#print axioms Oct.One.action_complete
