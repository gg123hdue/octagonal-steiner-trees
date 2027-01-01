import BridgeRoute
import OctSymmetry
/-! The rebuilt sketch is the original network up to rod orientation and permutations. The proof is natural under any point map. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open RealGeometry (unitPoint Same six unitDrawing)

variable {M J : Type} {T : Topology M J} {P : Pose T}
variable {k : ℕ} {s : ℝ} {f : Frame r s k} {name : Option M → Disk.Idx}
variable {e : M ⊕ J} {x y : Node M J} {a b : Limb M J}

def chord (h : Node M J → V) (T : Topology M J) (e : M ⊕ J) :=
  segment (h (T.parent e),h (some e))

theorem Across.chord_eq (h : Across T e x y) (g : Node M J → V) :
    segment (g x,g y) = chord g T e := by
  unfold chord
  apply (segment_iff _ _).mpr
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr rfl
  · exact .inl rfl

def Pose.faces (P : Pose T) (F : V → V) (x : Node M J) := F (unitPoint (P.point x))

def rodImage (F : V → V) (e : Pt ℝ × Pt ℝ) :=
  segment (F (unitPoint e.1),F (unitPoint e.2))

theorem Pose.lines (P : Pose T) (fit : P.Located f name)
    (run : Track T P.ink x a) (F : V → V) :
    (((P.draw name a).rods f).map (rodImage F)).Perm
      (a.edges.map (chord (P.faces F) T)) := by
  induction run with
  | tip => exact List.Perm.refl _
  | @fork e j l v z _ _ left right il iv =>
    rw [Pose.draw,Tree.rods,List.map_append,List.map_append,Limb.edges,P.root fit,P.root fit]
    have first := left.link.rev.chord_eq (P.faces F)
    have last := right.link.rev.chord_eq (P.faces F)
    change (_ ++ _ ++ [segment (P.faces F (joint j),P.faces F l.root),
                         segment (P.faces F (joint j),P.faces F v.root)]).Perm _
    rw [first,last,List.map_cons,List.map_cons,List.map_append]
    exact List.perm_append_comm.trans ((il.append iv).append_left _)

variable [Fintype M] [Fintype J]

def native (T : Topology M J) (z : Node M J → V) : Sketch V :=
  ⟨Finset.univ.toList.map (fun i => z (leaf i)),T.net z⟩

theorem Glued.marks_original (g : Glued T P.ink a b) (fit : P.Located f name)
    (F : V → V) :
    ((unitDrawing f (P.draw name a) (P.draw name b)).map F).marks.Perm
      (native T (P.faces F)).marks := by
  unfold Pose.Located at fit
  have h := g.marks.map (fun i => P.faces F (leaf i))
  simp only [unitDrawing,together,Sketch.map,Sketch.join,Tree.sketch,P.marks,native,
    List.map_append,List.map_map,Function.comp_def,fit]
  simpa only [List.map_append,Pose.faces] using h

theorem Glued.lines_original (g : Glued T P.ink a b) (fit : P.Located f name)
    (F : V → V) :
    (((unitDrawing f (P.draw name a) (P.draw name b)).map F).rods.map segment).Perm
      ((native T (P.faces F)).rods.map segment) := by
  have all := g.edges.map (chord (P.faces F) T)
  have all' : ((a.full b).map (chord (P.faces F) T)).Perm
      ((native T (P.faces F)).rods.map segment) := by
    rw [native,Motion.Tree.net,List.map_map,Function.comp_def]
    exact all
  apply List.Perm.trans _ all'
  suffices (((together f (P.draw name a) (P.draw name b)).rods).map (rodImage F)).Perm
      ((a.full b).map (chord (P.faces F) T)) by
    simp only [unitDrawing,Sketch.map,List.map_map,Function.comp_def]
    exact this
  rw [together,Sketch.join,List.map_append,List.map_append,P.root fit,P.root fit]
  have first := P.lines fit g.left F
  have last := P.lines fit g.right F
  change (_ ++ _ ++ [segment (P.faces F a.root,P.faces F b.root)]).Perm _
  rw [g.left.link.chord_eq,Limb.full,Limb.all,List.map_append,List.map_cons]
  exact List.perm_append_comm.trans ((first.append last).cons _)

theorem Glued.original (g : Glued T P.ink a b) (fit : P.Located f name)
    {F : V → V} (model : Same ((unitDrawing f (P.draw name a) (P.draw name b)).map F) six) :
    Same (native T (P.faces F)) six := by
  have marks := g.marks_original fit F
  have lines := g.lines_original fit F
  exact ⟨marks.symm.trans model.marks,lines.symm.trans model.rods,
    marks.nodup model.once,lines.nodup model.simple⟩

def Rigid (T : Topology M J) (z : Node M J → V) : Prop :=
  ∃ (a : V) (F : V → V), Move F ∧ Same (native T (fun i => a + F (z i))) six

omit [Fintype M] [Fintype J] in
theorem Pose.face_formula (P : Pose T) (k : ℕ) (anchor O : V) :
    let F := rectify T P.pivot P.t P.ref
    let G := RealGeometry.orient k
    P.faces (RealGeometry.align k anchor) = fun i =>
      (RealGeometry.shift k + G (P.translate-anchor-F O)) +
        G (F (O + T.nodePoint P.t P.len i)) := by
  dsimp only
  funext i
  rw [Pose.faces,Pose.point,unit_scaled,RealGeometry.align,
    (rectify_move T P.pivot P.t P.ref).add_eq,add_assoc,
    ←(RealGeometry.orient_move k).add_eq]
  congr 2
  abel

theorem Glued.rigid (g : Glued T P.ink a b) (fit : P.Located f name)
    (O : V) {k : ℕ} {anchor : V}
    (model : Same ((unitDrawing f (P.draw name a) (P.draw name b)).map
      (RealGeometry.align k anchor)) six) :
    Rigid T (fun i => O+T.nodePoint P.t P.len i) := by
  have h := g.original fit model
  rw [P.face_formula k anchor O] at h
  exact ⟨_,_,(RealGeometry.orient_move k).comp (rectify_move T P.pivot P.t P.ref),h⟩

end Oct.Bridge.Rooted
