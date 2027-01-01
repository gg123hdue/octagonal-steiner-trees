import BridgeTests
/- Spoke counts for actual lifted sector widths.
No assumption that distinct spokes develop to distinct rays. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

def width (j : Nat) : Nat := if j%3=2 then 2 else 1
def sweep : Nat → Nat → Nat
  | _,0 => 0
  | j,n+1 => width j + sweep ((j+1)%6) n

theorem gates_congr (k g v : Nat) (h : g%8=v%8) : normals k g = normals k v := by
  have hh : (g+k%4)%8=(v+k%4)%8 := by omega
  simp only [normals,hh]

theorem spikes_congr (k g v n : Nat) (h : g%8=v%8) :
    spikes k g n = spikes k v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spikes,spikes,ih,gates_congr k (g+n+1) (v+n+1) (by omega)]

theorem spikes_add (k g d n : Nat) :
    spikes k g (d+n)=spikes k g d+spikes k (g+d) n := by
  induction n with
  | zero => simp [spikes]
  | succ n ih => rw [←Nat.add_assoc,spikes,ih,spikes]; simp only [Nat.add_assoc]

theorem stepCount (k j : Nat) (hj : j<6) :
    spikes k (sect k j) (width j) = 1 ∧
    (sect k j + width j)%8=sect k ((j+1)%6)%8 := by
  have e : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  have f : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases f with u|u|u|u|u|u <;> subst j <;>
    rcases e with v|v|v|v <;> simp [width,spikes,sect,normals,v]

theorem spikes_sweep (k j n : Nat) (hj : j<6) :
    spikes k (sect k j) (sweep j n)=n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,b⟩ := stepCount k j hj
    rw [sweep,spikes_add,a,spikes_congr _ _ _ _ b,ih _ (by omega),Nat.add_comm]

theorem spikes_eight (k g : Nat) : spikes k g 8=6 := by
  have alt (v : Nat) :
      normals k (g+v+1)=normals 0 ((g+k%4)%8+v+1) := by
    have h : (g+v+1+k%4)%8=((g+k%4)%8+v+1+0%4)%8 := by omega
    simp only [normals,h]
  have e : spikes k g 8 = spikes 0 ((g+k%4)%8) 8 := by
    simp only [spikes,alt]; rw [alt 0]
  rw [e]
  generalize h : (g+k%4)%8=v
  have f : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 := by omega
  rcases f with u|u|u|u|u|u|u|u <;> rw [u] <;> decide +kernel

theorem spikes_laps (k g n a : Nat) :
    spikes k g (n+8*a) = spikes k g n + 6*a := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ,←Nat.add_assoc,spikes_add,spikes_eight,ih];omega

/-- Raw lifted endpoint data. The fractional sector displacement of the
boundary side cancels from the angle sum. -/
structure Gap (k d j b tau A B : Nat) : Prop where
  lower : (A + sect k j + 1)%8=d
  upper : (B + b)%8=(sect k j + 4)%8
  last : b<8
  sum : 1+A+B=tau

theorem gap_read {k d j b tau A B : Nat} (h : Gap k d j b tau A B)
    (carry : Nat) {ds zs ts : List Nat} {rest : List Corner}
    (valid : rest ∈ readings k (b::ds) zs ts B) :
    (⟨spikes k (sect k j) (carry+A+1),j,firstLoad d,zero,0⟩ : Corner)::rest ∈
      readings k (d::b::ds) (j::zs) (tau::ts) carry := by
  let g := sect k j
  let l := (d+7-g)%8
  let w := (g+12-b)%8
  let used := l+w+1
  let p := (tau-used)/8
  obtain ⟨dl,du,lb,eq⟩ := h
  have hg : g<8 := by unfold g sect;omega
  have left : A=l+8*(A/8) := by unfold l g;omega
  have right : B=w+8*(B/8) := by unfold w g;omega
  have pos : ¬tau<used := by unfold used;omega
  have close : (tau-used)%8=0 := by unfold used;omega
  have div : p=A/8+B/8 := by unfold p used;omega
  have back : B=w+8*(p-A/8) := by omega
  have now : spikes k g (carry+A+1) = spikes k g (carry+l+1)+6*(A/8) := by
    rw [←spikes_laps];congr 1;omega
  rw [readings,ite_eq_right (by
    simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne]
    exact not_or_intro pos (by exact fun hn => hn close))]
  apply List.mem_flatMap.mpr
  refine ⟨A/8,List.mem_range.mpr (by change A/8<p+1;omega),List.mem_map.mpr ?_⟩
  refine ⟨rest,?_,?_⟩
  · change rest ∈ readings k (b::ds) zs ts (w+8*(p-A/8))
    rw [←back];exact valid
  · rw [now]

end Oct.Bridge
