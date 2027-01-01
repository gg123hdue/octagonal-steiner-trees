import BridgeFork
import Model
/- All marks, every joint, and all straight geometric rods. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

structure Sketch (A : Type) where
  marks : List A
  rods : List (A × A)

variable {A B C : Type}
def Sketch.map (g : A → B) (d : Sketch A) : Sketch B :=
  ⟨d.marks.map g,d.rods.map fun p => (g p.1,g p.2)⟩
def Sketch.join (x y : Sketch A) (ls : List (A × A)) : Sketch A :=
  ⟨x.marks++y.marks,x.rods++y.rods++ls⟩

theorem Sketch.maps (x : Sketch A) (g : A → B) (h : B → C) :
    (x.map g).map h = x.map (fun p => h (g p)) := by
  simp only [map,List.map_map];rfl
theorem Sketch.joins (x y : Sketch A) (ls : List (A × A)) (g : A → B) :
    (x.join y ls).map g =
      (x.map g).join (y.map g) (ls.map fun p => (g p.1,g p.2)) := by
  simp only [join,map,List.map_append]
def unpack (d : Drawing) : Sketch Site := ⟨d.marks,d.rods⟩
theorem unpack_place (d : Drawing) (g : Site → Site) :
    unpack (d.place g) = (unpack d).map g := rfl
theorem unpack_attach (d e : Drawing) (ls : List (Site × Site)) :
    unpack (d.attach e ls) = (unpack d).join (unpack e) ls := rfl

variable {k : Nat}
def Tree.sketch (f : Frame r s k) (x : Tree R) : Sketch (Pt R) :=
  ⟨x.labels.map f.atIdx,x.rods f⟩
theorem sketch_join (f : Frame r s k) (h : Nat) (z : Pt R) (a b : R) (l u : Tree R) :
    (Tree.joint h z a b l u).sketch f =
      (l.sketch f).join (u.sketch f) [(z,l.root f),(z,u.root f)] := by
  simp only [Tree.sketch,Tree.labels,Tree.rods,List.map_append,Sketch.join]

def Matching (f : Frame r s k) (pos : Bool) (x : Tree R) (L : Branch) :=
  (unpack (L.spec.draw k)).map (ev r s) =
    (x.sketch f).map (fun p => p.localize pos (f.atIdx x.start))

theorem match_tip (f : Frame r s k) (pos : Bool) (h : Nat) (v : Idx) :
    Matching f pos (.mark h v) (single h) := by
  have e := (Placed.mark f h v pos).root
  change ev r s ptZero = (f.atIdx v).localize pos (f.atIdx v) at e
  simp only [Matching,unpack,single,Spec.draw,Sketch.map,List.map_cons,List.map_nil,
    e,Tree.sketch,Tree.labels,Tree.rods,Tree.start]

variable {f : Frame r s k} {pos : Bool} {h : Nat} {z : Pt R} {a b : R}
  {l u : Tree R} {L U : Branch}

theorem Matching.opposite (hm : Matching f (!pos) l L) :
    (unpack ((L.spec.draw k).place Site.rev)).map (ev r s) =
    (l.sketch f).map (fun p => p.localize pos (f.atIdx l.start)) := by
  unfold Matching at hm
  rw [unpack_place,Sketch.maps]
  simp only [ev_rev]
  rw [←Sketch.maps _ (ev r s) Pt.rev,hm,Sketch.maps]
  simp only [rev_chart]

theorem Matching.transfer (hm : Matching f (!pos) u U) {w : Site} {base : Pt R}
    (v : ev r s w = (f.atIdx u.start).localize pos base) :
    (unpack ((U.spec.draw k).place (fun p => w.minus p))).map (ev r s) =
    (u.sketch f).map (fun p => p.localize pos base) := by
  unfold Matching at hm
  rw [unpack_place,Sketch.maps]
  simp only [ev_sub,v]
  rw [←Sketch.maps _ (ev r s) (Pt.minus ((f.atIdx u.start).localize pos base)),hm,Sketch.maps]
  simp only [move_chart]

theorem match_joint {e : Nat} {p q : R}
    (bl : Build r s t k L p) (bu : Build r s t k U q)
    (pl : Placed f (!pos) l L) (pu : Placed f (!pos) u U)
    (ml : Matching f (!pos) l L) (mu : Matching f (!pos) u U)
    (w : ev r s (point k ((side e).sub L.rim.stop)) =
       (f.atIdx u.start).localize pos (f.atIdx l.start))
    (loc : Placed f pos (.joint h z a b l u) (fork k L U e).out) :
    Matching f pos (.joint h z a b l u) (fork k L U e).out := by
  have spec : (fork k L U e).out.spec = Spec.merge e L.spec U.spec := rfl
  rw [Matching,spec,Spec.draw,data_of_build bl,data_of_build bu,unpack_attach,Sketch.joins,
      ml.opposite,mu.transfer w,sketch_join,Sketch.joins]
  simp only [List.map_cons,List.map_nil,ev_rev,ev_sub,loc.root,pl.root,pu.root,
    w,Tree.root,Tree.start,rev_chart,move_chart]

end Oct.Bridge
