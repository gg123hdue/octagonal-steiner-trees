import BridgeAngles
/- Consecutive leaf paths and their intervening cut-off disks. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

namespace Tree
def arrival : Tree R → List Nat
  | .mark .. => []
  | .joint h _ _ _ l _ => turnL h::l.arrival

def departure : Tree R → List Nat
  | .mark .. => []
  | .joint h _ _ _ _ u => u.departure++[turnR h]

def paths : Tree R → List (List Nat)
  | .mark .. => []
  | .joint h _ _ _ l u =>
    l.paths++(l.departure++turnM h::u.arrival)::u.paths

theorem arrival_measure (x : Tree R) : turnTotal x.arrival=x.enter := by
  induction x with
  | mark => rfl
  | joint _ _ _ _ _ _ ih _ => rw [arrival,turnTotal,ih,enter,Nat.add_comm]
theorem departure_measure (x : Tree R) : turnTotal x.departure=x.leave := by
  induction x with
  | mark => rfl
  | joint _ _ _ _ _ _ _ ih => simp [departure,turnTotal_append,ih,turnTotal,leave]

theorem paths_measure (x : Tree R) : x.paths.map turnTotal=x.turns := by
  induction x with
  | mark => rfl
  | joint _ _ _ _ _ _ il iu =>
    simp only [paths,List.map_append,List.map_cons,turnTotal_append,departure_measure,
      turnTotal,arrival_measure,il,iu,turns,Nat.add_assoc]
theorem paths_size (x : Tree R) : x.paths.length=x.count-1 := by
  rw [←x.turns_length,←x.paths_measure,List.length_map]

def fullPaths (x y : Tree R) := x.paths++(x.departure++y.arrival)::y.paths

theorem full_measure (x y : Tree R) :
    (x.fullPaths y).map turnTotal=x.turns++(x.leave+y.enter)::y.turns := by
  simp only [fullPaths,List.map_append,List.map_cons,turnTotal_append,
    departure_measure,arrival_measure,paths_measure]

theorem full_size (x y : Tree R) : (x.fullPaths y).length=x.count+y.count-1 := by
  rw [fullPaths,List.length_append,List.length_cons,paths_size,paths_size]
  have p := x.count_pos
  have q := y.count_pos
  omega
end Tree

variable {k : Nat} {G : Geometry r t k} {x y : Tree R}
inductive Panels (G : Geometry r t k) : Nat → List (List Nat) → Prop where
  | nil (i : Nat) : Panels G i []
  | cons {i : Nat} {path : List Nat} {paths : List (List Nat)}
      (sector : Panel R (G.front i) (G.back (i+1)) path) (rest : Panels G (i+1) paths) :
      Panels G i (path::paths)

theorem Panels.measure {i : Nat} {ps : List (List Nat)} (h : Panels G i ps) :
    ps.map turnTotal=run G.angle i ps.length := by
  induction h with
  | nil => rfl
  | cons p _ ih => rw [List.map_cons,List.length_cons,run_next,p.angle,ih];rfl

structure Atlas (G : Geometry r t k) (x y : Tree R) : Prop where
  sites : x.labels++y.labels=run G.M.label 1 G.M.m
  rays : x.heads true++y.heads false=run G.dir 1 G.M.m
  regions : Panels G 1 (x.fullPaths y)

theorem Atlas.read (d : Atlas G x y) : Read G x y := by
  have h := congrArg List.length d.sites
  rw [List.length_append,run_length] at h
  have eq : G.M.m=x.count+y.count := h.symm
  refine ⟨eq,by rw [←eq,d.sites],by rw [←eq,d.rays],?_⟩
  have u := d.regions.measure
  rw [Tree.full_measure,Tree.full_size] at u
  exact u

theorem Atlas.boundary (d : Atlas G x y) : Boundary r t k x y :=
  .generic G d.read

end Oct.Bridge
