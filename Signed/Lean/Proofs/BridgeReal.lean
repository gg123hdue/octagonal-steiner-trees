import BridgeFinish
import OctFinal
import OctLatticeFrame
import OctLatticeSymmetry
/-! Returning from the 40/80 search scales to genuine unit sides and lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.RealGeometry
open Oct.Lattice
open Disk

abbrev V := ℝ × ℝ
abbrev Rod := V × V

def unitPoint (p : Pt ℝ) : V := (p.x / 40, p.y / 40)
def unitRef (p : V) : V := (p.1 / 80, p.2 / 80)
def length (d : Sketch V) := (d.rods.map fun z => N (z.2-z.1)).sum
def unitDrawing {k : ℕ} {s : ℝ} (f : Frame r s k) (x y : Tree ℝ) :=
  (together f x y).map unitPoint

theorem magnitude_abs (x : ℝ) : magnitude x = |x| := by
  unfold magnitude
  split
  · exact (abs_of_nonneg ‹0 ≤ x›).symm
  · exact (abs_of_neg (lt_of_not_ge ‹¬0 ≤ x›)).symm

theorem oct_N (p : Pt ℝ) : oct r p = N p.val := by
  simp only [oct, magnitude_abs, N, Pt.val, q]
  split
  · rename_i e
    rw [max_eq_right e,min_eq_left e]
  · rename_i e
    rw [max_eq_left (le_of_not_ge e),min_eq_right (le_of_not_ge e)]

theorem oct_net (x y : Pt ℝ) : oct r (y.minus x) = 40 * N (unitPoint y-unitPoint x) := by
  rw [oct_N,show (y.minus x).val = (40:ℝ) • (unitPoint y-unitPoint x) by
    ext <;> simp [Pt.val,Pt.minus,unitPoint] <;> ring,N_smul,abs_of_pos (by norm_num : (0:ℝ)<40)]

theorem paid_length (d : Sketch (Pt ℝ)) :
    Tree.paid r d.rods=40 * length (d.map unitPoint) := by
  unfold length
  simp only [Sketch.map,List.map_map,Function.comp_def]
  induction d.rods with
  | nil => simp [Tree.paid]
  | cons x xs ih => rw [Tree.paid,oct_net,ih,List.map_cons,List.sum_cons,mul_add]

def orient (k : ℕ) : V → V :=
  if k=6 then fun p => ((cw p).1,-(cw p).2) else fun p => -(cw p)

theorem orient_move (k : ℕ) : Move (orient k) := by
  unfold orient
  split
  · exact flipY_move.comp cw_move
  · exact neg_move.comp cw_move

def shift (k : ℕ) : V := if k=6 then (r/4,1/2+r/4) else 0
def align (k : ℕ) (base p : V) := shift k + orient k (p-base)
theorem align_unit (k : ℕ) (b x : Pt ℝ) :
    unitRef (canonicalSite r k (relative b x)) = align k (unitPoint b) (unitPoint x) := by
  by_cases hk : k=6
  · ext <;> simp [unitRef,canonicalSite,Disk.normalize,relative,Pt.localize,Pt.face,Pt.minus,
                    align,unitPoint,orient,shift,Oct.Lattice.cw,u,hk] <;> ring
  · ext <;> simp [unitRef,canonicalSite,Disk.normalize,relative,Pt.localize,Pt.face,Pt.minus,
                    align,unitPoint,orient,shift,Oct.Lattice.cw,u,hk] <;> ring

theorem align_isometry (k : ℕ) (b x y : V) :
    N (align k b x-align k b y) = N (x-y) := by
  rw [align,align,add_sub_add_left_eq_sub,←(orient_move k).sub,sub_sub_sub_cancel_right,
    (orient_move k).norm]

def unitRod (p : Rod → Prop) : Rod → Prop := fun z => p ((80:ℝ) • z.1, (80:ℝ) • z.2)
theorem enlarge (p : V) : (80:ℝ) • (unitRef p) = p := by
  ext <;> simp [unitRef] <;> ring
theorem reduce (p : V) : unitRef ((80:ℝ) • p) = p := by
  ext <;> simp [unitRef]

theorem rod_injective : Function.Injective unitRod := by
  intro p q h
  funext z
  have h' := congrFun h (unitRef z.1,unitRef z.2)
  simp only [unitRod,enlarge,Prod.mk.eta] at h'
  exact h'

theorem enlarge_iff (x y : V) : (80:ℝ) • x = y ↔ x = unitRef y :=
  ⟨fun h => by rw [←h,reduce],fun h => by rw [h,enlarge]⟩

theorem segment_unit (p : Rod) :
    unitRod (segment p) = segment (unitRef p.1,unitRef p.2) := by
  funext z
  cases p; cases z
  simp only [unitRod,segment,swapped,Prod.mk.injEq,enlarge_iff]

def B₀ : V := (r/4,1/2+r/4)
def C₀ : V := (-(1+r)/4,3/4)
def J₀ : V := (0,1/2)
def W₀ : V := (-(2+r)/8,(2+r)/8)

def six : Sketch V :=
  let j₁ := J₀ + W₀
  let j₂ := j₁ + J₀
  let j₃ := j₂ + W₀
  ⟨[0,B₀,C₀,C₀+B₀,C₀+C₀,C₀+C₀+B₀],
   [(0,J₀),(B₀,J₀),(C₀,j₁),(C₀+B₀,j₂),(C₀+C₀,j₃),(C₀+C₀+B₀,j₃),
    (J₀,j₁),(j₁,j₂),(j₂,j₃)]⟩

def readXY (z : XY) := unitRef (XYvalue r z)
theorem read_add (x y : XY) : readXY (plusXY x y) = readXY x + readXY y := by
  ext <;> simp [readXY,unitRef,XYvalue,plusXY,Disk.value,Disk.Q.add] <;> ring
theorem read_zero : readXY originXY = 0 := by
  ext <;> norm_num [readXY,originXY,unitRef,XYvalue,Disk.value]
theorem read_B : readXY vecB = B₀ := by
  ext <;> norm_num [readXY,vecB,B₀,unitRef,XYvalue,Disk.value] <;> ring
theorem read_C : readXY vecC = C₀ := by
  ext <;> norm_num [readXY,vecC,C₀,unitRef,XYvalue,Disk.value];ring
theorem read_J : readXY vecJ = J₀ := by
  ext <;> norm_num [readXY,vecJ,J₀,unitRef,XYvalue,Disk.value]
theorem read_W : readXY vecW = W₀ := by
  ext <;> norm_num [readXY,vecW,W₀,unitRef,XYvalue,Disk.value] <;> ring

theorem read_six : (reference.map (XYvalue r)).map unitRef = six.marks := by
  rw [List.map_map]
  change reference.map readXY = _
  simp only [reference,six,List.map_cons,List.map_nil,twice,read_add,read_zero,read_B,read_C]

theorem read_network :
    (network.map (asRod r)).map unitRod = six.rods.map segment := by
  have eq : (fun p => unitRod (asRod r p)) =
      (fun p => segment (readXY p.1,readXY p.2)) := funext (fun _ => segment_unit _)
  rw [List.map_map,Function.comp_def,eq]
  simp only [network,six,List.map_cons,List.map_nil,
    twice,read_add,read_zero,read_B,read_C,read_J,read_W]

/-- The congruence compares *multisets*, forgetting neither repeated
developed marks nor multiplicities of rods with opposite orientations. -/
structure Same (d e : Sketch V) : Prop where
  marks : d.marks.Perm e.marks
  rods : (d.rods.map segment).Perm (e.rods.map segment)
  once : d.marks.Nodup
  simple : (d.rods.map segment).Nodup

theorem unit_injective : Function.Injective unitRef := by
  intro x y h
  calc
    x = (80:ℝ) • unitRef x := (enlarge x).symm
    _ = (80:ℝ) • unitRef y := by rw [h]
    _ = y := enlarge y

theorem unit_model {d : Sketch (Pt ℝ)} {k : ℕ} {b : Pt ℝ}
    (p : ExactModel r k (d.map (relative b))) :
    Same ((d.map unitPoint).map (align k (unitPoint b))) six := by
  have u := p.sites.map unitRef
  have v := p.rods.map unitRod
  have um := p.once.map unit_injective
  have vm := p.simple.map rod_injective
  rw [read_six] at u
  rw [read_network] at v
  simp only [Sketch.map,List.map_map,Function.comp_def,canonicalRod,segment_unit,align_unit]
    at u v um vm ⊢
  refine ⟨u,?_,um,?_⟩
  · simpa only [List.map_map,Function.comp_def] using v
  · simpa only [List.map_map,Function.comp_def] using vm

variable {k : ℕ} {s t : ℝ} {f : Frame r s k} {x y : Tree ℝ}

theorem unit_cost (f : Frame r s k) (x y : Tree ℝ) :
    total f x y=40 * length (unitDrawing f x y) := paid_length _

theorem unit_six_or_strict (h : Physical f t x y) :
    alpha * (((x.count+y.count:ℕ):ℝ) - 1) < length (unitDrawing f x y) ∨
      (x.count+y.count=6 ∧ s=1 ∧ (k=6 ∨ k=7) ∧
       length (unitDrawing f x y) = 5*alpha ∧ Move (orient k) ∧
       Same ((unitDrawing f x y).map (align k (unitPoint (f.atIdx x.start)))) six) := by
  have coeff : 28+4*r=40*alpha := by unfold alpha;ring
  have cost := unit_cost f x y
  rcases h.six_or_strict with strict|⟨one,mode,count,price,witness⟩
  · rw [coeff] at strict
    exact .inl (by linarith only [cost,strict])
  · rw [coeff] at price
    exact .inr ⟨count,one,mode,by linarith only [price,cost],orient_move k,unit_model witness⟩

theorem unit_bound (h : Physical f t x y) :
    alpha * (((x.count+y.count:ℕ):ℝ) - 1) ≤ length (unitDrawing f x y) := by
  rcases unit_six_or_strict h with strict|⟨n,_,_,eq,_⟩
  · exact strict.le
  · rw [n,eq]
    norm_num [mul_comm]

end Oct.Bridge.RealGeometry
